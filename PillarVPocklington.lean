/-
  PillarVPocklington.lean — Standalone Mathlib-free Lean 4.36.0 KERNEL_ONLY
  deterministic Pocklington primality certificate for p_106 = 2^106 - 117
  and irreducibility of x^2 + 1 over F_{p_106}.
  Disjoint namespace PillarVPocklington (prefix pillar_v_pock_*).
  Keeps PillarV.lean byte-for-byte frozen (d458f61e3983..., 137/137).
-/

namespace PillarVPocklington

def IsPrime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

private theorem mul_mod_zero_l (m n : Nat) : (m * n) % m = 0 :=
  Nat.mod_eq_zero_of_dvd ⟨n, rfl⟩

private theorem dvd_mul_l (d a b : Nat) (h : d ∣ a) : d ∣ a * b := by
  rcases h with ⟨k, rfl⟩
  exact ⟨k * b, Nat.mul_assoc d k b⟩

private theorem dvd_mul_r (d a b : Nat) (h : d ∣ b) : d ∣ a * b := by
  rcases h with ⟨k, rfl⟩
  exact ⟨a * k, Nat.mul_left_comm a d k⟩

private theorem dvd_sub_of_eq (d x y z : Nat) (hx : d ∣ x) (hy : d ∣ y) (h : x = y + z) :
    d ∣ z := by
  rcases hx with ⟨a, ha⟩
  rcases hy with ⟨b, hb⟩
  have hab : b ≤ a := by
    by_cases hle : b ≤ a
    · exact hle
    · rcases Nat.eq_zero_or_pos d with rfl | hpos
      · simp only [Nat.zero_mul] at ha hb; omega
      · have hlt : d * a < d * b := Nat.mul_lt_mul_of_pos_left (by omega : a < b) hpos
        omega
  refine ⟨a - b, ?_⟩
  have hsplit : d * a = d * b + d * (a - b) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hab]
  rw [ha, hb, hsplit] at h
  exact Nat.add_left_cancel h.symm

private theorem mod_mod_of_dvd (d n x : Nat) (h : d ∣ n) : (x % n) % d = x % d := by
  rcases h with ⟨k, rfl⟩
  have hx := Nat.div_add_mod x (d * k)
  have h1 : x = d * (k * (x / (d * k))) + x % (d * k) := by
    rw [← Nat.mul_assoc]; exact hx.symm
  calc (x % (d * k)) % d
      = (0 + (x % (d * k)) % d) % d := by rw [Nat.zero_add, Nat.mod_mod]
    _ = ((d * (k * (x / (d * k)))) % d + (x % (d * k)) % d) % d := by rw [mul_mod_zero_l]
    _ = (d * (k * (x / (d * k))) + x % (d * k)) % d := by rw [← Nat.add_mod]
    _ = x % d := by rw [← h1]

private theorem mod_eq_one_dvd_pred (d x : Nat) (h : x % d = 1) : d ∣ x - 1 := by
  refine ⟨x / d, ?_⟩
  have hx := Nat.div_add_mod x d
  omega

private theorem not_dvd_of_bezout (d x n u v : Nat) (hd : 2 ≤ d) (hdn : d ∣ n)
    (hbez : u * x = v * n + 1) : ¬ (d ∣ x) := by
  intro hdx
  have h1 : d ∣ u * x := dvd_mul_r d u x hdx
  have h2 : d ∣ v * n := dvd_mul_r d v n hdn
  have h3 : d ∣ 1 := dvd_sub_of_eq d (u * x) (v * n) 1 h1 h2 hbez
  have := Nat.eq_one_of_dvd_one h3
  omega

-- ---------------------------------------------------------------------------
-- Constructive Bezout & Euclid's lemma (zero Nat.gcd)
-- ---------------------------------------------------------------------------
private theorem bezoutAux : ∀ (fuel a b : Nat), b < fuel →
    ∃ g u v : Nat, g ∣ a ∧ g ∣ b ∧ (u * a = v * b + g ∨ v * b = u * a + g)
  | 0, _, _, h => by omega
  | fuel + 1, a, b, h => by
    by_cases hb : b = 0
    · subst hb
      exact ⟨a, 1, 0, Nat.dvd_refl a, ⟨0, rfl⟩,
        Or.inl (by simp only [Nat.one_mul, Nat.zero_mul, Nat.zero_add])⟩
    · have hlt : a % b < b := Nat.mod_lt a (by omega)
      rcases bezoutAux fuel b (a % b) (by omega) with ⟨g, u, v, hgb, hgm, heq⟩
      have hdiv := Nat.div_add_mod a b
      have hga : g ∣ a := by
        rw [← hdiv]
        exact Nat.dvd_add (dvd_mul_l g b _ hgb) hgm
      refine ⟨g, v, u + v * (a / b), hga, hgb, ?_⟩
      have hmul : v * a = v * (a / b) * b + v * (a % b) := by
        calc v * a = v * (b * (a / b) + a % b) := by rw [hdiv]
          _ = v * (b * (a / b)) + v * (a % b) := Nat.mul_add v _ _
          _ = v * (a / b) * b + v * (a % b) := by
            rw [Nat.mul_assoc, Nat.mul_comm b (a / b), ← Nat.mul_assoc]
      rcases heq with h1 | h2
      · right
        calc (u + v * (a / b)) * b = u * b + v * (a / b) * b := Nat.add_mul _ _ _
          _ = v * (a % b) + g + v * (a / b) * b := by rw [h1]
          _ = v * (a / b) * b + v * (a % b) + g := by omega
          _ = v * a + g := by rw [hmul]
      · left
        calc v * a = v * (a / b) * b + v * (a % b) := hmul
          _ = v * (a / b) * b + (u * b + g) := by rw [h2]
          _ = u * b + v * (a / b) * b + g := by omega
          _ = (u + v * (a / b)) * b + g := by rw [← Nat.add_mul]

private theorem prime_coprime_of_not_dvd (p k : Nat) (hp : IsPrime p) (hnd : ¬ (p ∣ k)) :
    ∃ u v : Nat, u * p = v * k + 1 ∨ v * k = u * p + 1 := by
  rcases bezoutAux (k + 1) p k (by omega) with ⟨g, u, v, hgp, hgk, heq⟩
  rcases hp.2 g hgp with rfl | rfl
  · exact ⟨u, v, heq⟩
  · exact False.elim (hnd hgk)

private theorem dvd_mul_of_bezout (a b c : Nat)
    (h : ∃ u v : Nat, u * a = v * b + 1 ∨ v * b = u * a + 1)
    (hbc : a ∣ b * c) : a ∣ c := by
  rcases h with ⟨u, v, h1 | h2⟩
  · have hm : u * a * c = v * (b * c) + c := by
      calc u * a * c = (v * b + 1) * c := by rw [h1]
        _ = v * b * c + c := by rw [Nat.add_mul, Nat.one_mul]
        _ = v * (b * c) + c := by rw [Nat.mul_assoc]
    exact dvd_sub_of_eq a (u * a * c) (v * (b * c)) c
      (dvd_mul_l a (u * a) c (Nat.dvd_mul_left a u))
      (dvd_mul_r a v (b * c) hbc) hm
  · have hm : v * (b * c) = u * a * c + c := by
      calc v * (b * c) = v * b * c := by rw [Nat.mul_assoc]
        _ = (u * a + 1) * c := by rw [h2]
        _ = u * a * c + c := by rw [Nat.add_mul, Nat.one_mul]
    exact dvd_sub_of_eq a (v * (b * c)) (u * a * c) c
      (dvd_mul_r a v (b * c) hbc)
      (dvd_mul_l a (u * a) c (Nat.dvd_mul_left a u)) hm

private theorem prime_dvd_mul (p a b : Nat) (hp : IsPrime p) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (dvd_mul_of_bezout p a b (prime_coprime_of_not_dvd p a hp ha) h)

private theorem coprime_primes_dvd_mul (q1 q2 m : Nat)
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hne : q1 ≠ q2)
    (h1 : q1 ∣ m) (h2 : q2 ∣ m) : q1 * q2 ∣ m := by
  have hnd : ¬ (q1 ∣ q2) := by
    intro hd
    rcases hq2.2 q1 hd with rfl | heq
    · have := hq1.1; omega
    · exact hne heq
  rcases h2 with ⟨c, rfl⟩
  rcases dvd_mul_of_bezout q1 q2 c (prime_coprime_of_not_dvd q1 q2 hq1 hnd) h1 with ⟨k, rfl⟩
  exact ⟨k, Nat.mul_left_comm q2 q1 k⟩

-- ---------------------------------------------------------------------------
-- Constructive primality test & smallest prime divisor
-- ---------------------------------------------------------------------------
private def smallestDivFrom (n k : Nat) : Nat → Nat
  | 0 => n
  | fuel + 1 =>
    if k * k > n then n
    else if n % k = 0 then k
    else smallestDivFrom n (k + 1) fuel

private theorem smallestDivFrom_le_sq (n : Nat) :
    ∀ fuel k : Nat, 2 ≤ k →
      let d := smallestDivFrom n k fuel
      d = n ∨ (d ∣ n ∧ 2 ≤ d ∧ d * d ≤ n ∧ ∀ e, k ≤ e → e < d → ¬ (e ∣ n))
  | 0, _, _ => Or.inl rfl
  | fuel + 1, k, hk => by
    unfold smallestDivFrom
    by_cases hgt : k * k > n
    · rw [ite_eq_left hgt]; exact Or.inl rfl
    · rw [ite_eq_right hgt]
      by_cases hmod : n % k = 0
      · rw [ite_eq_left hmod]
        exact Or.inr ⟨Nat.dvd_of_mod_eq_zero hmod, hk, by omega, fun e he hlt => by omega⟩
      · rw [ite_eq_right hmod]
        rcases smallestDivFrom_le_sq n fuel (k + 1) (by omega) with heq | ⟨hd, hd2, hsq, hmin⟩
        · exact Or.inl heq
        · refine Or.inr ⟨hd, hd2, hsq, ?_⟩
          intro e he hlt hde
          by_cases hek : e = k
          · subst hek; exact hmod (Nat.mod_eq_zero_of_dvd hde)
          · exact hmin e (by omega) hlt hde

private theorem no_small_dvd_isPrime (n : Nat) (hn : 2 ≤ n)
    (h : ∀ d : Nat, 2 ≤ d → d * d ≤ n → ¬ (d ∣ n)) : IsPrime n := by
  refine ⟨hn, ?_⟩
  intro d hd
  by_cases h0 : d = 0
  · subst h0; rcases hd with ⟨k, hk⟩; simp only [Nat.zero_mul] at hk; omega
  · by_cases h1 : d = 1
    · exact Or.inl h1
    · by_cases hdn : d = n
      · exact Or.inr hdn
      · exfalso
        rcases hd with ⟨k, rfl⟩
        have hk2 : 2 ≤ k := by
          by_cases hk0 : k = 0
          · subst hk0; simp only [Nat.mul_zero] at hn; omega
          · by_cases hk1 : k = 1
            · subst hk1; simp only [Nat.mul_one] at hdn; contradiction
            · omega
        by_cases hsq : d * d ≤ d * k
        · exact h d (by omega) hsq ⟨k, rfl⟩
        · have hk_le : k ≤ d := by
            by_cases hlk : k ≤ d
            · exact hlk
            · have := Nat.mul_le_mul_left d (by omega : d ≤ k); omega
          have hksq : k * k ≤ d * k := Nat.mul_le_mul_right k hk_le
          exact h k hk2 hksq ⟨d, Nat.mul_comm d k⟩

private theorem prime_or_small_prime_factor (n : Nat) (hn : 2 ≤ n) :
    IsPrime n ∨ ∃ d : Nat, IsPrime d ∧ d ∣ n ∧ d * d ≤ n := by
  have hspec := smallestDivFrom_le_sq n n 2 (Nat.le_refl 2)
  rcases hspec with heq | ⟨hd, hd2, hsq, hmin⟩
  · left
    refine no_small_dvd_isPrime n hn ?_
    intro d hd2 hsq hdn
    have aux : ∀ (fuel k : Nat), 2 ≤ k → d ≥ k →
        k + fuel > d → smallestDivFrom n k fuel = n → False := by
      intro fuel
      induction fuel with
      | zero => intro k _ _ hkf _; omega
      | succ f ih =>
        intro k hk hdk hkf hs
        unfold smallestDivFrom at hs
        by_cases hgt : k * k > n
        · have : k * k ≤ d * d := Nat.mul_le_mul hdk hdk; omega
        · rw [ite_eq_right hgt] at hs
          by_cases hm : n % k = 0
          · rw [ite_eq_left hm] at hs
            have hlt_k : k < k * k := by
              calc k = k * 1 := (Nat.mul_one k).symm
                _ < k * k := Nat.mul_lt_mul_of_pos_left (by omega : 1 < k) (by omega : 0 < k)
            omega
          · rw [ite_eq_right hm] at hs
            by_cases hdk_eq : d = k
            · subst hdk_eq; exact hm (Nat.mod_eq_zero_of_dvd hdn)
            · exact ih (k + 1) (by omega) (by omega) (by omega) hs
    have hd_le_n : d ≤ n := Nat.le_of_dvd (by omega) hdn
    exact aux n 2 (Nat.le_refl 2) hd2 (by omega) heq
  · right
    refine ⟨smallestDivFrom n 2 n, no_small_dvd_isPrime _ hd2 ?_, hd, hsq⟩
    intro e he2 hesq hed
    have he_lt : e < smallestDivFrom n 2 n := by
      by_cases hlt : e < smallestDivFrom n 2 n
      · exact hlt
      · have hle : smallestDivFrom n 2 n ≤ e := by omega
        have : smallestDivFrom n 2 n * 2 ≤ e * e := by
          calc smallestDivFrom n 2 n * 2 ≤ smallestDivFrom n 2 n * smallestDivFrom n 2 n :=
                Nat.mul_le_mul_left _ hd2
            _ ≤ e * e := Nat.mul_le_mul hle hle
        omega
    exact hmin e he2 he_lt (Nat.dvd_trans hed hd)

private def hasDivFrom (n k : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if k * k > n then false
    else if n % k = 0 then true
    else hasDivFrom n (k + 1) fuel

private theorem hasDivFrom_false_no_dvd (n : Nat) :
    ∀ fuel k : Nat, 2 ≤ k → hasDivFrom n k fuel = false →
      ∀ d : Nat, k ≤ d → d * d ≤ n → d < k + fuel → ¬ (d ∣ n)
  | 0, _, _, _, _, hkd, _, hlt, _ => by omega
  | fuel + 1, k, hk, hf, d, hkd, hsq, hlt, hdn => by
    unfold hasDivFrom at hf
    by_cases hgt : k * k > n
    · have : k * k ≤ d * d := Nat.mul_le_mul hkd hkd; omega
    · rw [ite_eq_right hgt] at hf
      by_cases hm : n % k = 0
      · rw [ite_eq_left hm] at hf; cases hf
      · rw [ite_eq_right hm] at hf
        by_cases hdk : d = k
        · subst hdk; exact hm (Nat.mod_eq_zero_of_dvd hdn)
        · exact hasDivFrom_false_no_dvd n fuel (k + 1) (by omega) hf d (by omega) hsq (by omega) hdn

private theorem isPrime_of_hasDivFrom (n fuel : Nat) (hn : 2 ≤ n)
    (hf : hasDivFrom n 2 fuel = false) (hcov : ∀ d : Nat, d * d ≤ n → d < 2 + fuel) :
    IsPrime n := by
  refine no_small_dvd_isPrime n hn ?_
  intro d hd2 hsq
  exact hasDivFrom_false_no_dvd n fuel 2 (Nat.le_refl 2) hf d hd2 hsq (hcov d hsq)

-- ---------------------------------------------------------------------------
-- Binomial theorem & Fermat's Little Theorem (pure Nat, zero Mathlib)
-- ---------------------------------------------------------------------------
private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_zero_right (n : Nat) : binom n 0 = 1 := rfl

private theorem binom_eq_zero_of_lt : ∀ n k : Nat, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [binom, binom_eq_zero_of_lt n k (by omega), binom_eq_zero_of_lt n (k + 1) (by omega)]

private theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    simp only [binom, binom_self n, binom_eq_zero_of_lt n (n + 1) (by omega), Nat.add_zero]

private theorem binom_one_right : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by
    change binom n 0 + binom n 1 = n + 1
    rw [binom_zero_right, binom_one_right n]
    omega

private theorem mul_binom_succ : ∀ n k : Nat,
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k
  | 0, 0 => rfl
  | 0, _ + 1 => by simp only [binom, Nat.add_zero, Nat.mul_zero]
  | n + 1, 0 => by
    change 1 * binom (n + 2) 1 = (n + 2) * binom (n + 1) 0
    rw [Nat.one_mul, binom_one_right (n + 2), binom_zero_right (n + 1), Nat.mul_one]
  | n + 1, k + 1 => by
    have h1 := mul_binom_succ n k
    have h2 := mul_binom_succ n (k + 1)
    calc (k + 2) * binom (n + 2) (k + 2)
        = (k + 2) * (binom (n + 1) (k + 1) + binom (n + 1) (k + 2)) := rfl
      _ = (k + 2) * binom (n + 1) (k + 1) + (k + 2) * binom (n + 1) (k + 2) := Nat.mul_add _ _ _
      _ = ((k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1)) + (n + 1) * binom n (k + 1) := by
          rw [h2, show k + 2 = (k + 1) + 1 by rfl, Nat.add_mul, Nat.one_mul]
      _ = ((n + 1) * binom n k + binom (n + 1) (k + 1)) + (n + 1) * binom n (k + 1) := by
          rw [h1]
      _ = (n + 1) * (binom n k + binom n (k + 1)) + binom (n + 1) (k + 1) := by
          rw [Nat.mul_add]; omega
      _ = (n + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := rfl
      _ = (n + 2) * binom (n + 1) (k + 1) := by
          rw [show n + 2 = (n + 1) + 1 by rfl, Nat.add_mul, Nat.one_mul]

private theorem prime_dvd_binom (p k : Nat) (hp : IsPrime p) (hk0 : 0 < k) (hkp : k < p) :
    p ∣ binom p k := by
  have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
  have hk1 : k = (k - 1) + 1 := by omega
  have heq : k * binom p k = p * binom (p - 1) (k - 1) := by
    have h := mul_binom_succ (p - 1) (k - 1)
    rwa [← hp1, ← hk1] at h
  have hpd : p ∣ k * binom p k := ⟨binom (p - 1) (k - 1), heq⟩
  rcases prime_dvd_mul p k (binom p k) hp hpd with hk_dvd | hb_dvd
  · have := Nat.le_of_dvd hk0 hk_dvd; omega
  · exact hb_dvd

private def sumBinom (a n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => sumBinom a n k + binom n (k + 1) * a ^ (k + 1)

private theorem sumBinom_succ_exp (a n : Nat) : ∀ k : Nat,
    sumBinom a (n + 1) k = sumBinom a n k + (match k with | 0 => 0 | j + 1 => a * sumBinom a n j)
  | 0 => by simp only [sumBinom, Nat.add_zero]
  | k + 1 => by
    have ih := sumBinom_succ_exp a n k
    simp only [sumBinom, binom, Nat.add_mul, Nat.pow_succ]
    rw [ih]
    cases k with
    | zero =>
      simp only [sumBinom, binom_zero_right, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
      omega
    | succ j =>
      simp only [sumBinom]
      rw [Nat.mul_add]
      have : binom n (j + 1) * (a ^ (j + 1) * a) = a * (binom n (j + 1) * a ^ (j + 1)) := by
        rw [Nat.mul_comm (a ^ (j + 1)) a, ← Nat.mul_assoc, Nat.mul_comm (binom n (j + 1)) a, Nat.mul_assoc]
      rw [this]
      omega

private theorem binomial_thm (a : Nat) : ∀ n : Nat, (a + 1) ^ n = sumBinom a n n
  | 0 => rfl
  | n + 1 => by
    have ih := binomial_thm a n
    have hstep := sumBinom_succ_exp a n (n + 1)
    have htop : sumBinom a n (n + 1) = sumBinom a n n := by
      simp only [sumBinom, binom_eq_zero_of_lt n (n + 1) (by omega), Nat.zero_mul, Nat.add_zero]
    rw [hstep, htop]
    dsimp only
    rw [← ih, Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((a + 1) ^ n) a]

private theorem sumBinom_mod_prime (a p : Nat) (hp : IsPrime p) :
    ∀ k : Nat, k < p → sumBinom a p k % p = 1 % p
  | 0, _ => rfl
  | k + 1, hlt => by
    have ih := sumBinom_mod_prime a p hp k (by omega)
    have hdiv : p ∣ binom p (k + 1) := prime_dvd_binom p (k + 1) hp (by omega) hlt
    have hm : (binom p (k + 1) * a ^ (k + 1)) % p = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_l p (binom p (k + 1)) _ hdiv)
    simp only [sumBinom]
    rw [Nat.add_mod, ih, hm, Nat.add_zero, Nat.mod_mod]

private theorem flt_pow (p : Nat) (hp : IsPrime p) : ∀ a : Nat, a ^ p % p = a % p
  | 0 => by
    have hp0 : 0 < p := by have := hp.1; omega
    simp only [Nat.zero_pow hp0]
  | a + 1 => by
    have ih := flt_pow p hp a
    have hlast : ∀ n : Nat, 1 ≤ n → sumBinom a n n = sumBinom a n (n - 1) + a ^ n := by
      intro n hn1
      cases n with
      | zero => omega
      | succ m => simp only [sumBinom, binom_self, Nat.one_mul, Nat.add_sub_cancel]
    have hbin := binomial_thm a p
    have hsb := hlast p (by have := hp.1; omega)
    rw [hbin, hsb, Nat.add_mod, sumBinom_mod_prime a p hp (p - 1) (by have := hp.1; omega),
        ih, ← Nat.add_mod, Nat.add_comm 1 a]

private theorem one_le_pow_local (a : Nat) (ha : 1 ≤ a) : ∀ n : Nat, 1 ≤ a ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul (one_le_pow_local a ha n) ha

private theorem flt_pred (p a : Nat) (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    a ^ (p - 1) % p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have ha1 : 1 ≤ a := by
    by_cases ha0 : a = 0
    · subst ha0; exact False.elim (hnd ⟨0, rfl⟩)
    · omega
  have hpow : a ^ p = a * a ^ (p - 1) := by
    have h : a ^ ((p - 1) + 1) = a * a ^ (p - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rwa [show p - 1 + 1 = p by omega] at h
  have hle : 1 ≤ a ^ (p - 1) := one_le_pow_local a ha1 (p - 1)
  have heq : a * a ^ (p - 1) = a + a * (a ^ (p - 1) - 1) := by
    have : a * a ^ (p - 1) = a * (1 + (a ^ (p - 1) - 1)) := by
      rw [show 1 + (a ^ (p - 1) - 1) = a ^ (p - 1) by omega]
    rw [this, Nat.mul_add, Nat.mul_one]
  have hflt : a ^ p % p = a % p := flt_pow p hp a
  rw [hpow, heq] at hflt
  have hdiv_prod : p ∣ a * (a ^ (p - 1) - 1) := by
    have hmod : (a * (a ^ (p - 1) - 1)) % p = 0 := by
      have hsub := Nat.add_mod a (a * (a ^ (p - 1) - 1)) p
      rw [hflt] at hsub
      have ha_lt : a % p < p := Nat.mod_lt a (by omega)
      have hb_lt : (a * (a ^ (p - 1) - 1)) % p < p := Nat.mod_lt _ (by omega)
      by_cases hsum : a % p + (a * (a ^ (p - 1) - 1)) % p < p
      · rw [Nat.mod_eq_of_lt hsum] at hsub; omega
      · have hwrap : (a % p + (a * (a ^ (p - 1) - 1)) % p) % p =
            a % p + (a * (a ^ (p - 1) - 1)) % p - p := by
          have := Nat.mod_eq_sub_mod (by omega : p ≤ a % p + (a * (a ^ (p - 1) - 1)) % p)
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [hwrap] at hsub; omega
    exact Nat.dvd_of_mod_eq_zero hmod
  rcases prime_dvd_mul p a (a ^ (p - 1) - 1) hp hdiv_prod with hda | hdp
  · exact False.elim (hnd hda)
  · rcases hdp with ⟨k, hk⟩
    have : a ^ (p - 1) = p * k + 1 := by omega
    rw [this, Nat.add_mod, mul_mod_zero_l, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

-- ---------------------------------------------------------------------------
-- Chunked binary modular exponentiation (<= 16 recursion depth, zero maxRecDepth)
-- ---------------------------------------------------------------------------
private theorem pow_mod_base (b m : Nat) : ∀ e : Nat, (b % m) ^ e % m = b ^ e % m
  | 0 => rfl
  | e + 1 => by
    have ih := pow_mod_base b m e
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

private def pmStep (fuel b e m a : Nat) : Nat × Nat × Nat :=
  match fuel with
  | 0 => (b, e, a)
  | f + 1 =>
    if e = 0 then (b, 0, a)
    else
      let a' := if e % 2 = 1 then (a * b) % m else a
      pmStep f ((b * b) % m) (e / 2) m a'

private theorem pmStep_inv : ∀ (fuel b e m a : Nat), 0 < m → a < m →
    let res := pmStep fuel b e m a
    res.2.2 < m ∧ (res.2.2 * res.1 ^ res.2.1) % m = (a * b ^ e) % m
  | 0, _, _, _, _, _, ha => ⟨ha, rfl⟩
  | f + 1, b, e, m, a, hm, ha => by
    unfold pmStep
    by_cases h0 : e = 0
    · subst h0; simp only [ite_true]; exact ⟨ha, rfl⟩
    · rw [ite_eq_right h0]
      have hsq : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
        rw [← Nat.pow_two, ← Nat.pow_mul]
      by_cases hodd : e % 2 = 1
      · rw [ite_eq_left hodd]
        have hacc' : (a * b) % m < m := Nat.mod_lt _ hm
        rcases pmStep_inv f ((b * b) % m) (e / 2) m ((a * b) % m) hm hacc' with ⟨hlt, heq⟩
        refine ⟨hlt, ?_⟩
        rw [heq, Nat.mul_mod, Nat.mod_mod, pow_mod_base (b * b) m (e / 2), hsq, ← Nat.mul_mod]
        congr 1
        have he : e = 1 + 2 * (e / 2) := by omega
        calc a * b * b ^ (2 * (e / 2))
            = a * (b ^ 1 * b ^ (2 * (e / 2))) := by rw [Nat.pow_one, Nat.mul_assoc]
          _ = a * b ^ (1 + 2 * (e / 2)) := by rw [← Nat.pow_add]
          _ = a * b ^ e := by rw [← he]
      · rw [ite_eq_right hodd]
        rcases pmStep_inv f ((b * b) % m) (e / 2) m a hm ha with ⟨hlt, heq⟩
        refine ⟨hlt, ?_⟩
        rw [heq, Nat.mul_mod, pow_mod_base (b * b) m (e / 2), hsq, ← Nat.mul_mod]
        congr 1
        have he : e = 2 * (e / 2) := by omega
        rw [he]

private theorem pow_mul_mod_one (a k s d : Nat) (h : a ^ k % d = 1) (hd : 2 ≤ d) :
    a ^ (k * s) % d = 1 := by
  induction s with
  | zero => simp only [Nat.mul_zero, Nat.pow_zero, Nat.mod_eq_of_lt (by omega : 1 < d)]
  | succ s ih =>
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_mod, ih, h, Nat.mul_one, Nat.mod_eq_of_lt (by omega : 1 < d)]

private theorem pow_gcd_aux : ∀ (fuel m k a d : Nat), k < fuel → 2 ≤ d →
    a ^ m % d = 1 → a ^ k % d = 1 →
    ∃ g : Nat, g ∣ m ∧ g ∣ k ∧ a ^ g % d = 1
  | 0, _, _, _, _, h, _, _, _ => by omega
  | fuel + 1, m, k, a, d, h, hd, hm, hk => by
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨m, Nat.dvd_refl m, ⟨0, rfl⟩, hm⟩
    · have hlt : m % k < k := Nat.mod_lt m (by omega)
      have hdiv := Nat.div_add_mod m k
      have hq1 : a ^ (k * (m / k)) % d = 1 := pow_mul_mod_one a k (m / k) d hk hd
      have hrm : a ^ (m % k) % d = 1 := by
        have hstep : a ^ m % d = (a ^ (k * (m / k)) % d * (a ^ (m % k) % d)) % d := by
          rw [← Nat.mul_mod, ← Nat.pow_add, hdiv]
        rw [hm, hq1, Nat.one_mul, Nat.mod_mod] at hstep
        exact hstep.symm
      rcases pow_gcd_aux fuel k (m % k) a d (by omega) hd hk hrm with ⟨g, hgk, hgm, hpg⟩
      refine ⟨g, ?_, hgk, hpg⟩
      rw [← hdiv]
      exact Nat.dvd_add (dvd_mul_l g k _ hgk) hgm

-- ---------------------------------------------------------------------------
-- Pocklington's Criterion (1-prime and 2-prime forms)
-- ---------------------------------------------------------------------------
private theorem pock_factor_dvd_pred (n q a r d u v : Nat)
    (hn : 2 ≤ n) (hq : IsPrime q) (hqd : q ∣ n - 1)
    (hd : IsPrime d) (hdn : d ∣ n)
    (hpow : a ^ (n - 1) % n = 1)
    (hr : a ^ ((n - 1) / q) % n = r)
    (hbez : u * (r - 1) = v * n + 1) :
    q ∣ d - 1 := by
  have hpow_d : a ^ (n - 1) % d = 1 := by
    have := mod_mod_of_dvd d n (a ^ (n - 1)) hdn
    rw [hpow, Nat.mod_eq_of_lt (by have := hd.1; omega)] at this
    exact this.symm
  have hnd : ¬ (d ∣ a) := by
    intro hda
    have : d ∣ a ^ (n - 1) := by
      rcases show ∃ k, n - 1 = k + 1 from ⟨n - 2, by omega⟩ with ⟨k, hk⟩
      rw [hk, Nat.pow_succ]; exact dvd_mul_r d _ a hda
    have := Nat.mod_eq_zero_of_dvd this
    omega
  have hflt : a ^ (d - 1) % d = 1 := flt_pred d a hd hnd
  rcases pow_gcd_aux n (d - 1) (n - 1) a d (by omega) hd.1 hflt hpow_d with ⟨g, hgd, hgn, hpg⟩
  have hqg : q ∣ g := by
    by_cases h : q ∣ g
    · exact h
    · exfalso
      rcases hqd with ⟨t, ht⟩
      have hcop_gq : ∃ u' v' : Nat, u' * g = v' * q + 1 ∨ v' * q = u' * g + 1 := by
        rcases prime_coprime_of_not_dvd q g hq h with ⟨u', v', heq⟩
        exact ⟨v', u', heq.symm⟩
      have hgt : g ∣ t := dvd_mul_of_bezout g q t hcop_gq (by rwa [← ht])
      rcases hgt with ⟨s, hs⟩
      have ht_eq : (n - 1) / q = t := by
        rw [ht, Nat.mul_div_cancel_left t (by have := hq.1; omega)]
      have hpt_d : a ^ t % d = 1 := by
        rw [hs]; exact pow_mul_mod_one a g s d hpg hd.1
      have hmod_r : r % d = 1 := by
        rw [← hr, ht_eq, mod_mod_of_dvd d n _ hdn, hpt_d]
      have hd_r : d ∣ r - 1 := mod_eq_one_dvd_pred d r hmod_r
      exact not_dvd_of_bezout d (r - 1) n u v hd.1 hdn hbez hd_r
  exact Nat.dvd_trans hqg hgd

theorem pillar_v_pock_pocklington_one (n q a r u v : Nat)
    (hn : 2 ≤ n) (hsq : n < q * q)
    (hq : IsPrime q) (hqd : q ∣ n - 1)
    (hpow : a ^ (n - 1) % n = 1)
    (hr : a ^ ((n - 1) / q) % n = r)
    (hbez : u * (r - 1) = v * n + 1) :
    IsPrime n := by
  rcases prime_or_small_prime_factor n hn with hp | ⟨d, hd, hdn, hdsq⟩
  · exact hp
  · exfalso
    have hq_dvd : q ∣ d - 1 := pock_factor_dvd_pred n q a r d u v hn hq hqd hd hdn hpow hr hbez
    have hq_le : q ≤ d - 1 := Nat.le_of_dvd (by have := hd.1; omega) hq_dvd
    have hq_lt : q < d := by have := hd.1; omega
    have : q * q < d * d := Nat.mul_lt_mul_of_le_of_lt (by omega) hq_lt (by have := hd.1; omega)
    omega

theorem pillar_v_pock_pocklington_two (n q1 q2 a1 a2 r1 r2 u1 v1 u2 v2 : Nat)
    (hn : 2 ≤ n) (hsq : n < (q1 * q2) * (q1 * q2))
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hne : q1 ≠ q2)
    (hq1d : q1 ∣ n - 1) (hq2d : q2 ∣ n - 1)
    (hpow1 : a1 ^ (n - 1) % n = 1) (hpow2 : a2 ^ (n - 1) % n = 1)
    (hr1 : a1 ^ ((n - 1) / q1) % n = r1) (hr2 : a2 ^ ((n - 1) / q2) % n = r2)
    (hbez1 : u1 * (r1 - 1) = v1 * n + 1) (hbez2 : u2 * (r2 - 1) = v2 * n + 1) :
    IsPrime n := by
  rcases prime_or_small_prime_factor n hn with hp | ⟨d, hd, hdn, hdsq⟩
  · exact hp
  · exfalso
    have h1 := pock_factor_dvd_pred n q1 a1 r1 d u1 v1 hn hq1 hq1d hd hdn hpow1 hr1 hbez1
    have h2 := pock_factor_dvd_pred n q2 a2 r2 d u2 v2 hn hq2 hq2d hd hdn hpow2 hr2 hbez2
    have h12 : q1 * q2 ∣ d - 1 := coprime_primes_dvd_mul q1 q2 (d - 1) hq1 hq2 hne h1 h2
    have hle : q1 * q2 ≤ d - 1 := Nat.le_of_dvd (by have := hd.1; omega) h12
    have hlt_d : q1 * q2 < d := by have := hd.1; omega
    have : (q1 * q2) * (q1 * q2) < d * d :=
      Nat.mul_lt_mul_of_le_of_lt (by omega) hlt_d (by have := hd.1; omega)
    omega

-- ---------------------------------------------------------------------------
-- 7-Step Deterministic Primality Certificate for p_106 = 2^106 - 117
-- ---------------------------------------------------------------------------
def p106 : Nat := 81129638414606681695789005143947

theorem pillar_v_pock_p106_eq : p106 = 2 ^ 106 - 117 := by decide
theorem pillar_v_pock_p106_mod4 : p106 % 4 = 3 := by decide

private theorem prime_3433 : IsPrime 3433 :=
  isPrime_of_hasDivFrom 3433 60 (by omega) (by rfl) (by
    intro d hd
    by_cases h : d < 62
    · exact h
    · have := Nat.mul_le_mul (by omega : 62 ≤ d) (by omega : 62 ≤ d); omega)

private theorem prime_5399 : IsPrime 5399 :=
  isPrime_of_hasDivFrom 5399 75 (by omega) (by rfl) (by
    intro d hd
    by_cases h : d < 77
    · exact h
    · have := Nat.mul_le_mul (by omega : 77 ≤ d) (by omega : 77 ≤ d); omega)

private theorem pow_q2_full : (2 : Nat) ^ 75526 % 75527 = 1 := by
  have h0 : (1 : Nat) < 75527 := by decide
  have hb0 : (2 : Nat) % 75527 = 2 := by rfl
  have hs0 : ((1 : Nat) * (2 : Nat) ^ 75526) % 75527 = 2 ^ 75526 % 75527 := by
    rw [Nat.one_mul, ← hb0, pow_mod_base]
  have ⟨h1_lt, h1_eq⟩ := pmStep_inv 16 2 75526 75527 1 (by decide) h0
  have h1_r : pmStep 16 2 75526 75527 1 = (71355, 1, 39954) := by rfl
  rw [h1_r] at h1_eq h1_lt
  have ⟨h2_lt, h2_eq⟩ := pmStep_inv 16 71355 1 75527 39954 (by decide) h1_lt
  have h2_r : pmStep 16 71355 1 75527 39954 = (34374, 0, 1) := by rfl
  rw [h2_r] at h2_eq h2_lt
  have hfin : (1 : Nat) % 75527 = (2 : Nat) ^ 75526 % 75527 := by
    calc (1 : Nat) % 75527 = (1 * 34374 ^ 0) % 75527 := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (39954 * 71355 ^ 1) % 75527 := h2_eq
      _ = (1 * 2 ^ 75526) % 75527 := h1_eq
      _ = (2 : Nat) ^ 75526 % 75527 := hs0
  rw [Nat.mod_eq_of_lt h2_lt] at hfin
  exact hfin.symm

private theorem pow_q2_sub : (2 : Nat) ^ 22 % 75527 = 40319 := by
  have h0 : (1 : Nat) < 75527 := by decide
  have hb0 : (2 : Nat) % 75527 = 2 := by rfl
  have hs0 : ((1 : Nat) * (2 : Nat) ^ 22) % 75527 = 2 ^ 22 % 75527 := by
    rw [Nat.one_mul, ← hb0, pow_mod_base]
  have ⟨h1_lt, h1_eq⟩ := pmStep_inv 16 2 22 75527 1 (by decide) h0
  have h1_r : pmStep 16 2 22 75527 1 = (48914, 0, 40319) := by rfl
  rw [h1_r] at h1_eq h1_lt
  have hfin : (40319 : Nat) % 75527 = (2 : Nat) ^ 22 % 75527 := by
    calc (40319 : Nat) % 75527 = (40319 * 48914 ^ 0) % 75527 := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (1 * 2 ^ 22) % 75527 := h1_eq
      _ = (2 : Nat) ^ 22 % 75527 := hs0
  rw [Nat.mod_eq_of_lt h1_lt] at hfin
  exact hfin.symm

private theorem prime_75527 : IsPrime 75527 :=
  pillar_v_pock_pocklington_one 75527 3433 2 40319 1227 655
    (by decide) (by decide) prime_3433
    ⟨22, by decide⟩ pow_q2_full pow_q2_sub (by rfl)

private theorem pow_q3a_full : (2 : Nat) ^ 43223648938 % 43223648939 = 1 := by
  have h0 : (1 : Nat) < 43223648939 := by decide
  have hb0 : (2 : Nat) % 43223648939 = 2 := by rfl
  have hs0 : ((1 : Nat) * (2 : Nat) ^ 43223648938) % 43223648939 = 2 ^ 43223648938 % 43223648939 := by
    rw [Nat.one_mul, ← hb0, pow_mod_base]
  have ⟨h1_lt, h1_eq⟩ := pmStep_inv 16 2 43223648938 43223648939 1 (by decide) h0
  have h1_r : pmStep 16 2 43223648938 43223648939 1 = (8486956392, 659540, 5400653908) := by rfl
  rw [h1_r] at h1_eq h1_lt
  have ⟨h2_lt, h2_eq⟩ := pmStep_inv 16 8486956392 659540 43223648939 5400653908 (by decide) h1_lt
  have h2_r : pmStep 16 8486956392 659540 43223648939 5400653908 = (2881473705, 10, 38998941380) := by rfl
  rw [h2_r] at h2_eq h2_lt
  have ⟨h3_lt, h3_eq⟩ := pmStep_inv 16 2881473705 10 43223648939 38998941380 (by decide) h2_lt
  have h3_r : pmStep 16 2881473705 10 43223648939 38998941380 = (32100465011, 0, 1) := by rfl
  rw [h3_r] at h3_eq h3_lt
  have hfin : (1 : Nat) % 43223648939 = (2 : Nat) ^ 43223648938 % 43223648939 := by
    calc (1 : Nat) % 43223648939 = (1 * 32100465011 ^ 0) % 43223648939 := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (38998941380 * 2881473705 ^ 10) % 43223648939 := h3_eq
      _ = (5400653908 * 8486956392 ^ 659540) % 43223648939 := h2_eq
      _ = (1 * 2 ^ 43223648938) % 43223648939 := h1_eq
      _ = (2 : Nat) ^ 43223648938 % 43223648939 := hs0
  rw [Nat.mod_eq_of_lt h3_lt] at hfin
  exact hfin.symm

private theorem pow_q3a_sub : (2 : Nat) ^ 8005862 % 43223648939 = 11805669861 := by
  have h0 : (1 : Nat) < 43223648939 := by decide
  have hb0 : (2 : Nat) % 43223648939 = 2 := by rfl
  have hs0 : ((1 : Nat) * (2 : Nat) ^ 8005862) % 43223648939 = 2 ^ 8005862 % 43223648939 := by
    rw [Nat.one_mul, ← hb0, pow_mod_base]
  have ⟨h1_lt, h1_eq⟩ := pmStep_inv 16 2 8005862 43223648939 1 (by decide) h0
  have h1_r : pmStep 16 2 8005862 43223648939 1 = (8486956392, 122, 36736829227) := by rfl
  rw [h1_r] at h1_eq h1_lt
  have ⟨h2_lt, h2_eq⟩ := pmStep_inv 16 8486956392 122 43223648939 36736829227 (by decide) h1_lt
  have h2_r : pmStep 16 8486956392 122 43223648939 36736829227 = (120076091, 0, 11805669861) := by rfl
  rw [h2_r] at h2_eq h2_lt
  have hfin : (11805669861 : Nat) % 43223648939 = (2 : Nat) ^ 8005862 % 43223648939 := by
    calc (11805669861 : Nat) % 43223648939 = (11805669861 * 120076091 ^ 0) % 43223648939 := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (36736829227 * 8486956392 ^ 122) % 43223648939 := h2_eq
      _ = (1 * 2 ^ 8005862) % 43223648939 := h1_eq
      _ = (2 : Nat) ^ 8005862 % 43223648939 := hs0
  rw [Nat.mod_eq_of_lt h2_lt] at hfin
  exact hfin.symm

private theorem pow_q3b_full : (2 : Nat) ^ 43223648938 % 43223648939 = 1 := by
  have h0 : (1 : Nat) < 43223648939 := by decide
  have hb0 : (2 : Nat) % 43223648939 = 2 := by rfl
  have hs0 : ((1 : Nat) * (2 : Nat) ^ 43223648938) % 43223648939 = 2 ^ 43223648938 % 43223648939 := by
    rw [Nat.one_mul, ← hb0, pow_mod_base]
  have ⟨h1_lt, h1_eq⟩ := pmStep_inv 16 2 43223648938 43223648939 1 (by decide) h0
  have h1_r : pmStep 16 2 43223648938 43223648939 1 = (8486956392, 659540, 5400653908) := by rfl
  rw [h1_r] at h1_eq h1_lt
  have ⟨h2_lt, h2_eq⟩ := pmStep_inv 16 8486956392 659540 43223648939 5400653908 (by decide) h1_lt
  have h2_r : pmStep 16 8486956392 659540 43223648939 5400653908 = (2881473705, 10, 38998941380) := by rfl
  rw [h2_r] at h2_eq h2_lt
  have ⟨h3_lt, h3_eq⟩ := pmStep_inv 16 2881473705 10 43223648939 38998941380 (by decide) h2_lt
  have h3_r : pmStep 16 2881473705 10 43223648939 38998941380 = (32100465011, 0, 1) := by rfl
  rw [h3_r] at h3_eq h3_lt
  have hfin : (1 : Nat) % 43223648939 = (2 : Nat) ^ 43223648938 % 43223648939 := by
    calc (1 : Nat) % 43223648939 = (1 * 32100465011 ^ 0) % 43223648939 := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (38998941380 * 2881473705 ^ 10) % 43223648939 := h3_eq
      _ = (5400653908 * 8486956392 ^ 659540) % 43223648939 := h2_eq
      _ = (1 * 2 ^ 43223648938) % 43223648939 := h1_eq
      _ = (2 : Nat) ^ 43223648938 % 43223648939 := hs0
  rw [Nat.mod_eq_of_lt h3_lt] at hfin
  exact hfin.symm

private theorem pow_q3b_sub : (2 : Nat) ^ 572294 % 43223648939 = 16071633261 := by
  have h0 : (1 : Nat) < 43223648939 := by decide
  have hb0 : (2 : Nat) % 43223648939 = 2 := by rfl
  have hs0 : ((1 : Nat) * (2 : Nat) ^ 572294) % 43223648939 = 2 ^ 572294 % 43223648939 := by
    rw [Nat.one_mul, ← hb0, pow_mod_base]
  have ⟨h1_lt, h1_eq⟩ := pmStep_inv 16 2 572294 43223648939 1 (by decide) h0
  have h1_r : pmStep 16 2 572294 43223648939 1 = (8486956392, 8, 16654939489) := by rfl
  rw [h1_r] at h1_eq h1_lt
  have ⟨h2_lt, h2_eq⟩ := pmStep_inv 16 8486956392 8 43223648939 16654939489 (by decide) h1_lt
  have h2_r : pmStep 16 8486956392 8 43223648939 16654939489 = (35112814289, 0, 16071633261) := by rfl
  rw [h2_r] at h2_eq h2_lt
  have hfin : (16071633261 : Nat) % 43223648939 = (2 : Nat) ^ 572294 % 43223648939 := by
    calc (16071633261 : Nat) % 43223648939 = (16071633261 * 35112814289 ^ 0) % 43223648939 := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (16654939489 * 8486956392 ^ 8) % 43223648939 := h2_eq
      _ = (1 * 2 ^ 572294) % 43223648939 := h1_eq
      _ = (2 : Nat) ^ 572294 % 43223648939 := hs0
  rw [Nat.mod_eq_of_lt h2_lt] at hfin
  exact hfin.symm

private theorem prime_43223648939 : IsPrime 43223648939 :=
  pillar_v_pock_pocklington_two 43223648939 5399 75527 2 2 11805669861 16071633261
    12408679398 3389181061 2238360953 832278561
    (by decide) (by decide) prime_5399 prime_75527 (by decide)
    ⟨8005862, by decide⟩ ⟨572294, by decide⟩
    pow_q3a_full pow_q3b_full pow_q3a_sub pow_q3b_sub (by rfl) (by rfl)

private theorem pow_q4_full : (2 : Nat) ^ 2939208127852 % 2939208127853 = 1 := by
  have h0 : (1 : Nat) < 2939208127853 := by decide
  have hb0 : (2 : Nat) % 2939208127853 = 2 := by rfl
  have hs0 : ((1 : Nat) * (2 : Nat) ^ 2939208127852) % 2939208127853 = 2 ^ 2939208127852 % 2939208127853 := by
    rw [Nat.one_mul, ← hb0, pow_mod_base]
  have ⟨h1_lt, h1_eq⟩ := pmStep_inv 16 2 2939208127852 2939208127853 1 (by decide) h0
  have h1_r : pmStep 16 2 2939208127852 2939208127853 1 = (981596324501, 44848756, 444737947648) := by rfl
  rw [h1_r] at h1_eq h1_lt
  have ⟨h2_lt, h2_eq⟩ := pmStep_inv 16 981596324501 44848756 2939208127853 444737947648 (by decide) h1_lt
  have h2_r : pmStep 16 981596324501 44848756 2939208127853 444737947648 = (2758817490820, 684, 1983088109845) := by rfl
  rw [h2_r] at h2_eq h2_lt
  have ⟨h3_lt, h3_eq⟩ := pmStep_inv 16 2758817490820 684 2939208127853 1983088109845 (by decide) h2_lt
  have h3_r : pmStep 16 2758817490820 684 2939208127853 1983088109845 = (2183293366478, 0, 1) := by rfl
  rw [h3_r] at h3_eq h3_lt
  have hfin : (1 : Nat) % 2939208127853 = (2 : Nat) ^ 2939208127852 % 2939208127853 := by
    calc (1 : Nat) % 2939208127853 = (1 * 2183293366478 ^ 0) % 2939208127853 := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (1983088109845 * 2758817490820 ^ 684) % 2939208127853 := h3_eq
      _ = (444737947648 * 981596324501 ^ 44848756) % 2939208127853 := h2_eq
      _ = (1 * 2 ^ 2939208127852) % 2939208127853 := h1_eq
      _ = (2 : Nat) ^ 2939208127852 % 2939208127853 := hs0
  rw [Nat.mod_eq_of_lt h3_lt] at hfin
  exact hfin.symm

private theorem pow_q4_sub : (2 : Nat) ^ 68 % 2939208127853 = 2392755476886 := by
  have h0 : (1 : Nat) < 2939208127853 := by decide
  have hb0 : (2 : Nat) % 2939208127853 = 2 := by rfl
  have hs0 : ((1 : Nat) * (2 : Nat) ^ 68) % 2939208127853 = 2 ^ 68 % 2939208127853 := by
    rw [Nat.one_mul, ← hb0, pow_mod_base]
  have ⟨h1_lt, h1_eq⟩ := pmStep_inv 16 2 68 2939208127853 1 (by decide) h0
  have h1_r : pmStep 16 2 68 2939208127853 1 = (1223553434022, 0, 2392755476886) := by rfl
  rw [h1_r] at h1_eq h1_lt
  have hfin : (2392755476886 : Nat) % 2939208127853 = (2 : Nat) ^ 68 % 2939208127853 := by
    calc (2392755476886 : Nat) % 2939208127853 = (2392755476886 * 1223553434022 ^ 0) % 2939208127853 := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (1 * 2 ^ 68) % 2939208127853 := h1_eq
      _ = (2 : Nat) ^ 68 % 2939208127853 := hs0
  rw [Nat.mod_eq_of_lt h1_lt] at hfin
  exact hfin.symm

private theorem prime_2939208127853 : IsPrime 2939208127853 :=
  pillar_v_pock_pocklington_one 2939208127853 43223648939 2 2392755476886 24402903830 19865956833
    (by decide) (by decide) prime_43223648939
    ⟨68, by decide⟩ pow_q4_full pow_q4_sub (by rfl)

private theorem pow_q5_full : (2 : Nat) ^ 387975472876596 % 387975472876597 = 1 := by
  have h0 : (1 : Nat) < 387975472876597 := by decide
  have hb0 : (2 : Nat) % 387975472876597 = 2 := by rfl
  have hs0 : ((1 : Nat) * (2 : Nat) ^ 387975472876596) % 387975472876597 = 2 ^ 387975472876596 % 387975472876597 := by
    rw [Nat.one_mul, ← hb0, pow_mod_base]
  have ⟨h1_lt, h1_eq⟩ := pmStep_inv 16 2 387975472876596 387975472876597 1 (by decide) h0
  have h1_r : pmStep 16 2 387975472876596 387975472876597 1 = (360418161560668, 5920035902, 84224092549772) := by rfl
  rw [h1_r] at h1_eq h1_lt
  have ⟨h2_lt, h2_eq⟩ := pmStep_inv 16 360418161560668 5920035902 387975472876597 84224092549772 (by decide) h1_lt
  have h2_r : pmStep 16 360418161560668 5920035902 387975472876597 84224092549772 = (325139338213872, 90332, 174655079088308) := by rfl
  rw [h2_r] at h2_eq h2_lt
  have ⟨h3_lt, h3_eq⟩ := pmStep_inv 16 325139338213872 90332 387975472876597 174655079088308 (by decide) h2_lt
  have h3_r : pmStep 16 325139338213872 90332 387975472876597 174655079088308 = (325264357447080, 1, 26175211937804) := by rfl
  rw [h3_r] at h3_eq h3_lt
  have ⟨h4_lt, h4_eq⟩ := pmStep_inv 16 325264357447080 1 387975472876597 26175211937804 (by decide) h3_lt
  have h4_r : pmStep 16 325264357447080 1 387975472876597 26175211937804 = (24315995224026, 0, 1) := by rfl
  rw [h4_r] at h4_eq h4_lt
  have hfin : (1 : Nat) % 387975472876597 = (2 : Nat) ^ 387975472876596 % 387975472876597 := by
    calc (1 : Nat) % 387975472876597 = (1 * 24315995224026 ^ 0) % 387975472876597 := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (26175211937804 * 325264357447080 ^ 1) % 387975472876597 := h4_eq
      _ = (174655079088308 * 325139338213872 ^ 90332) % 387975472876597 := h3_eq
      _ = (84224092549772 * 360418161560668 ^ 5920035902) % 387975472876597 := h2_eq
      _ = (1 * 2 ^ 387975472876596) % 387975472876597 := h1_eq
      _ = (2 : Nat) ^ 387975472876596 % 387975472876597 := hs0
  rw [Nat.mod_eq_of_lt h4_lt] at hfin
  exact hfin.symm

private theorem pow_q5_sub : (2 : Nat) ^ 132 % 387975472876597 = 245907491684460 := by
  have h0 : (1 : Nat) < 387975472876597 := by decide
  have hb0 : (2 : Nat) % 387975472876597 = 2 := by rfl
  have hs0 : ((1 : Nat) * (2 : Nat) ^ 132) % 387975472876597 = 2 ^ 132 % 387975472876597 := by
    rw [Nat.one_mul, ← hb0, pow_mod_base]
  have ⟨h1_lt, h1_eq⟩ := pmStep_inv 16 2 132 387975472876597 1 (by decide) h0
  have h1_r : pmStep 16 2 132 387975472876597 1 = (42445403672842, 0, 245907491684460) := by rfl
  rw [h1_r] at h1_eq h1_lt
  have hfin : (245907491684460 : Nat) % 387975472876597 = (2 : Nat) ^ 132 % 387975472876597 := by
    calc (245907491684460 : Nat) % 387975472876597 = (245907491684460 * 42445403672842 ^ 0) % 387975472876597 := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (1 * 2 ^ 132) % 387975472876597 := h1_eq
      _ = (2 : Nat) ^ 132 % 387975472876597 := hs0
  rw [Nat.mod_eq_of_lt h1_lt] at hfin
  exact hfin.symm

private theorem prime_387975472876597 : IsPrime 387975472876597 :=
  pillar_v_pock_pocklington_one 387975472876597 2939208127853 2 245907491684460 281413469155326 178366121479589
    (by decide) (by decide) prime_2939208127853
    ⟨132, by decide⟩ pow_q5_full pow_q5_sub (by rfl)

private theorem pow_q6_full : (2 : Nat) ^ 2132313198929777112 % 2132313198929777113 = 1 := by
  have h0 : (1 : Nat) < 2132313198929777113 := by decide
  have hb0 : (2 : Nat) % 2132313198929777113 = 2 := by rfl
  have hs0 : ((1 : Nat) * (2 : Nat) ^ 2132313198929777112) % 2132313198929777113 = 2 ^ 2132313198929777112 % 2132313198929777113 := by
    rw [Nat.one_mul, ← hb0, pow_mod_base]
  have ⟨h1_lt, h1_eq⟩ := pmStep_inv 16 2 2132313198929777112 2132313198929777113 1 (by decide) h0
  have h1_r : pmStep 16 2 2132313198929777112 2132313198929777113 1 = (688530891888685669, 32536517317654, 1322247786032288748) := by rfl
  rw [h1_r] at h1_eq h1_lt
  have ⟨h2_lt, h2_eq⟩ := pmStep_inv 16 688530891888685669 32536517317654 2132313198929777113 1322247786032288748 (by decide) h1_lt
  have h2_r : pmStep 16 688530891888685669 32536517317654 2132313198929777113 1322247786032288748 = (1972512469606420604, 496467854, 1822934412910386973) := by rfl
  rw [h2_r] at h2_eq h2_lt
  have ⟨h3_lt, h3_eq⟩ := pmStep_inv 16 1972512469606420604 496467854 2132313198929777113 1822934412910386973 (by decide) h2_lt
  have h3_r : pmStep 16 1972512469606420604 496467854 2132313198929777113 1822934412910386973 = (1574151896040122981, 7575, 386241999556564254) := by rfl
  rw [h3_r] at h3_eq h3_lt
  have ⟨h4_lt, h4_eq⟩ := pmStep_inv 16 1574151896040122981 7575 2132313198929777113 386241999556564254 (by decide) h3_lt
  have h4_r : pmStep 16 1574151896040122981 7575 2132313198929777113 386241999556564254 = (1112566817947337944, 0, 1) := by rfl
  rw [h4_r] at h4_eq h4_lt
  have hfin : (1 : Nat) % 2132313198929777113 = (2 : Nat) ^ 2132313198929777112 % 2132313198929777113 := by
    calc (1 : Nat) % 2132313198929777113 = (1 * 1112566817947337944 ^ 0) % 2132313198929777113 := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (386241999556564254 * 1574151896040122981 ^ 7575) % 2132313198929777113 := h4_eq
      _ = (1822934412910386973 * 1972512469606420604 ^ 496467854) % 2132313198929777113 := h3_eq
      _ = (1322247786032288748 * 688530891888685669 ^ 32536517317654) % 2132313198929777113 := h2_eq
      _ = (1 * 2 ^ 2132313198929777112) % 2132313198929777113 := h1_eq
      _ = (2 : Nat) ^ 2132313198929777112 % 2132313198929777113 := hs0
  rw [Nat.mod_eq_of_lt h4_lt] at hfin
  exact hfin.symm

private theorem pow_q6_sub : (2 : Nat) ^ 5496 % 2132313198929777113 = 479365982081186394 := by
  have h0 : (1 : Nat) < 2132313198929777113 := by decide
  have hb0 : (2 : Nat) % 2132313198929777113 = 2 := by rfl
  have hs0 : ((1 : Nat) * (2 : Nat) ^ 5496) % 2132313198929777113 = 2 ^ 5496 % 2132313198929777113 := by
    rw [Nat.one_mul, ← hb0, pow_mod_base]
  have ⟨h1_lt, h1_eq⟩ := pmStep_inv 16 2 5496 2132313198929777113 1 (by decide) h0
  have h1_r : pmStep 16 2 5496 2132313198929777113 1 = (1200185557954495269, 0, 479365982081186394) := by rfl
  rw [h1_r] at h1_eq h1_lt
  have hfin : (479365982081186394 : Nat) % 2132313198929777113 = (2 : Nat) ^ 5496 % 2132313198929777113 := by
    calc (479365982081186394 : Nat) % 2132313198929777113 = (479365982081186394 * 1200185557954495269 ^ 0) % 2132313198929777113 := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (1 * 2 ^ 5496) % 2132313198929777113 := h1_eq
      _ = (2 : Nat) ^ 5496 % 2132313198929777113 := hs0
  rw [Nat.mod_eq_of_lt h1_lt] at hfin
  exact hfin.symm

private theorem prime_2132313198929777113 : IsPrime 2132313198929777113 :=
  pillar_v_pock_pocklington_one 2132313198929777113 387975472876597 2 479365982081186394 884351002416006035 198811219191628458
    (by decide) (by decide) prime_387975472876597
    ⟨5496, by decide⟩ pow_q6_full pow_q6_sub (by rfl)

private theorem pow_q7_full : (2 : Nat) ^ 5212866077423626108151100 % 5212866077423626108151101 = 1 := by
  have h0 : (1 : Nat) < 5212866077423626108151101 := by decide
  have hb0 : (2 : Nat) % 5212866077423626108151101 = 2 := by rfl
  have hs0 : ((1 : Nat) * (2 : Nat) ^ 5212866077423626108151100) % 5212866077423626108151101 = 2 ^ 5212866077423626108151100 % 5212866077423626108151101 := by
    rw [Nat.one_mul, ← hb0, pow_mod_base]
  have ⟨h1_lt, h1_eq⟩ := pmStep_inv 16 2 5212866077423626108151100 5212866077423626108151101 1 (by decide) h0
  have h1_r : pmStep 16 2 5212866077423626108151100 5212866077423626108151101 1 = (801660927252657099777704, 79542023886468904238, 3944686887259154120168558) := by rfl
  rw [h1_r] at h1_eq h1_lt
  have ⟨h2_lt, h2_eq⟩ := pmStep_inv 16 801660927252657099777704 79542023886468904238 5212866077423626108151101 3944686887259154120168558 (by decide) h1_lt
  have h2_r : pmStep 16 801660927252657099777704 79542023886468904238 5212866077423626108151101 3944686887259154120168558 = (2300773933102776059282689, 1213714964087965, 275787323158245872751069) := by rfl
  rw [h2_r] at h2_eq h2_lt
  have ⟨h3_lt, h3_eq⟩ := pmStep_inv 16 2300773933102776059282689 1213714964087965 5212866077423626108151101 275787323158245872751069 (by decide) h2_lt
  have h3_r : pmStep 16 2300773933102776059282689 1213714964087965 5212866077423626108151101 275787323158245872751069 = (5156559697885165829650063, 18519820619, 1316568203988627580789542) := by rfl
  rw [h3_r] at h3_eq h3_lt
  have ⟨h4_lt, h4_eq⟩ := pmStep_inv 16 5156559697885165829650063 18519820619 5212866077423626108151101 1316568203988627580789542 (by decide) h3_lt
  have h4_r : pmStep 16 5156559697885165829650063 18519820619 5212866077423626108151101 1316568203988627580789542 = (4628308925594267874391599, 282590, 2774438156851097692291462) := by rfl
  rw [h4_r] at h4_eq h4_lt
  have ⟨h5_lt, h5_eq⟩ := pmStep_inv 16 4628308925594267874391599 282590 5212866077423626108151101 2774438156851097692291462 (by decide) h4_lt
  have h5_r : pmStep 16 4628308925594267874391599 282590 5212866077423626108151101 2774438156851097692291462 = (1494597597421623235601102, 4, 2083657460753835719246236) := by rfl
  rw [h5_r] at h5_eq h5_lt
  have ⟨h6_lt, h6_eq⟩ := pmStep_inv 16 1494597597421623235601102 4 5212866077423626108151101 2083657460753835719246236 (by decide) h5_lt
  have h6_r : pmStep 16 1494597597421623235601102 4 5212866077423626108151101 2083657460753835719246236 = (4782920072620862635641898, 0, 1) := by rfl
  rw [h6_r] at h6_eq h6_lt
  have hfin : (1 : Nat) % 5212866077423626108151101 = (2 : Nat) ^ 5212866077423626108151100 % 5212866077423626108151101 := by
    calc (1 : Nat) % 5212866077423626108151101 = (1 * 4782920072620862635641898 ^ 0) % 5212866077423626108151101 := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (2083657460753835719246236 * 1494597597421623235601102 ^ 4) % 5212866077423626108151101 := h6_eq
      _ = (2774438156851097692291462 * 4628308925594267874391599 ^ 282590) % 5212866077423626108151101 := h5_eq
      _ = (1316568203988627580789542 * 5156559697885165829650063 ^ 18519820619) % 5212866077423626108151101 := h4_eq
      _ = (275787323158245872751069 * 2300773933102776059282689 ^ 1213714964087965) % 5212866077423626108151101 := h3_eq
      _ = (3944686887259154120168558 * 801660927252657099777704 ^ 79542023886468904238) % 5212866077423626108151101 := h2_eq
      _ = (1 * 2 ^ 5212866077423626108151100) % 5212866077423626108151101 := h1_eq
      _ = (2 : Nat) ^ 5212866077423626108151100 % 5212866077423626108151101 := hs0
  rw [Nat.mod_eq_of_lt h6_lt] at hfin
  exact hfin.symm

private theorem pow_q7_sub : (2 : Nat) ^ 2444700 % 5212866077423626108151101 = 4299173421927702740126828 := by
  have h0 : (1 : Nat) < 5212866077423626108151101 := by decide
  have hb0 : (2 : Nat) % 5212866077423626108151101 = 2 := by rfl
  have hs0 : ((1 : Nat) * (2 : Nat) ^ 2444700) % 5212866077423626108151101 = 2 ^ 2444700 % 5212866077423626108151101 := by
    rw [Nat.one_mul, ← hb0, pow_mod_base]
  have ⟨h1_lt, h1_eq⟩ := pmStep_inv 16 2 2444700 5212866077423626108151101 1 (by decide) h0
  have h1_r : pmStep 16 2 2444700 5212866077423626108151101 1 = (801660927252657099777704, 37, 1682125056852581419152862) := by rfl
  rw [h1_r] at h1_eq h1_lt
  have ⟨h2_lt, h2_eq⟩ := pmStep_inv 16 801660927252657099777704 37 5212866077423626108151101 1682125056852581419152862 (by decide) h1_lt
  have h2_r : pmStep 16 801660927252657099777704 37 5212866077423626108151101 1682125056852581419152862 = (3672316753927052751287165, 0, 4299173421927702740126828) := by rfl
  rw [h2_r] at h2_eq h2_lt
  have hfin : (4299173421927702740126828 : Nat) % 5212866077423626108151101 = (2 : Nat) ^ 2444700 % 5212866077423626108151101 := by
    calc (4299173421927702740126828 : Nat) % 5212866077423626108151101 = (4299173421927702740126828 * 3672316753927052751287165 ^ 0) % 5212866077423626108151101 := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (1682125056852581419152862 * 801660927252657099777704 ^ 37) % 5212866077423626108151101 := h2_eq
      _ = (1 * 2 ^ 2444700) % 5212866077423626108151101 := h1_eq
      _ = (2 : Nat) ^ 2444700 % 5212866077423626108151101 := hs0
  rw [Nat.mod_eq_of_lt h2_lt] at hfin
  exact hfin.symm

private theorem prime_5212866077423626108151101 : IsPrime 5212866077423626108151101 :=
  pillar_v_pock_pocklington_one 5212866077423626108151101 2132313198929777113 2 4299173421927702740126828 2496881017124349763912310 2059236578707998782274469
    (by decide) (by decide) prime_2132313198929777113
    ⟨2444700, by decide⟩ pow_q7_full pow_q7_sub (by rfl)

private theorem pow_p106_full : (2 : Nat) ^ 81129638414606681695789005143946 % 81129638414606681695789005143947 = 1 := by
  have h0 : (1 : Nat) < 81129638414606681695789005143947 := by decide
  have hb0 : (2 : Nat) % 81129638414606681695789005143947 = 2 := by rfl
  have hs0 : ((1 : Nat) * (2 : Nat) ^ 81129638414606681695789005143946) % 81129638414606681695789005143947 = 2 ^ 81129638414606681695789005143946 % 81129638414606681695789005143947 := by
    rw [Nat.one_mul, ← hb0, pow_mod_base]
  have ⟨h1_lt, h1_eq⟩ := pmStep_inv 16 2 81129638414606681695789005143946 81129638414606681695789005143947 1 (by decide) h0
  have h1_r : pmStep 16 2 81129638414606681695789005143946 81129638414606681695789005143947 1 = (47861664096745235197574273381602, 1237940039285380274899124223, 57081282307993515595907499396324) := by rfl
  rw [h1_r] at h1_eq h1_lt
  have ⟨h2_lt, h2_eq⟩ := pmStep_inv 16 47861664096745235197574273381602 1237940039285380274899124223 81129638414606681695789005143947 57081282307993515595907499396324 (by decide) h1_lt
  have h2_r : pmStep 16 47861664096745235197574273381602 1237940039285380274899124223 81129638414606681695789005143947 57081282307993515595907499396324 = (19820826094557116495053561100767, 18889465931478580854783, 4442743643455816191028741644034) := by rfl
  rw [h2_r] at h2_eq h2_lt
  have ⟨h3_lt, h3_eq⟩ := pmStep_inv 16 19820826094557116495053561100767 18889465931478580854783 81129638414606681695789005143947 4442743643455816191028741644034 (by decide) h2_lt
  have h3_r : pmStep 16 19820826094557116495053561100767 18889465931478580854783 81129638414606681695789005143947 4442743643455816191028741644034 = (33144307042890767884256060953853, 288230376151711743, 72869833051901286989568725417390) := by rfl
  rw [h3_r] at h3_eq h3_lt
  have ⟨h4_lt, h4_eq⟩ := pmStep_inv 16 33144307042890767884256060953853 288230376151711743 81129638414606681695789005143947 72869833051901286989568725417390 (by decide) h3_lt
  have h4_r : pmStep 16 33144307042890767884256060953853 288230376151711743 81129638414606681695789005143947 72869833051901286989568725417390 = (11882420752598580328500941889929, 4398046511103, 58692010577958038895020587233975) := by rfl
  rw [h4_r] at h4_eq h4_lt
  have ⟨h5_lt, h5_eq⟩ := pmStep_inv 16 11882420752598580328500941889929 4398046511103 81129638414606681695789005143947 58692010577958038895020587233975 (by decide) h4_lt
  have h5_r : pmStep 16 11882420752598580328500941889929 4398046511103 81129638414606681695789005143947 58692010577958038895020587233975 = (71728187456062406002273926542132, 67108863, 67950149395370688855213744404806) := by rfl
  rw [h5_r] at h5_eq h5_lt
  have ⟨h6_lt, h6_eq⟩ := pmStep_inv 16 71728187456062406002273926542132 67108863 81129638414606681695789005143947 67950149395370688855213744404806 (by decide) h5_lt
  have h6_r : pmStep 16 71728187456062406002273926542132 67108863 81129638414606681695789005143947 67950149395370688855213744404806 = (34447379331968837257150007916318, 1023, 55078881012894831435634953370374) := by rfl
  rw [h6_r] at h6_eq h6_lt
  have ⟨h7_lt, h7_eq⟩ := pmStep_inv 16 34447379331968837257150007916318 1023 81129638414606681695789005143947 55078881012894831435634953370374 (by decide) h6_lt
  have h7_r : pmStep 16 34447379331968837257150007916318 1023 81129638414606681695789005143947 55078881012894831435634953370374 = (479232, 0, 1) := by rfl
  rw [h7_r] at h7_eq h7_lt
  have hfin : (1 : Nat) % 81129638414606681695789005143947 = (2 : Nat) ^ 81129638414606681695789005143946 % 81129638414606681695789005143947 := by
    calc (1 : Nat) % 81129638414606681695789005143947 = (1 * 479232 ^ 0) % 81129638414606681695789005143947 := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (55078881012894831435634953370374 * 34447379331968837257150007916318 ^ 1023) % 81129638414606681695789005143947 := h7_eq
      _ = (67950149395370688855213744404806 * 71728187456062406002273926542132 ^ 67108863) % 81129638414606681695789005143947 := h6_eq
      _ = (58692010577958038895020587233975 * 11882420752598580328500941889929 ^ 4398046511103) % 81129638414606681695789005143947 := h5_eq
      _ = (72869833051901286989568725417390 * 33144307042890767884256060953853 ^ 288230376151711743) % 81129638414606681695789005143947 := h4_eq
      _ = (4442743643455816191028741644034 * 19820826094557116495053561100767 ^ 18889465931478580854783) % 81129638414606681695789005143947 := h3_eq
      _ = (57081282307993515595907499396324 * 47861664096745235197574273381602 ^ 1237940039285380274899124223) % 81129638414606681695789005143947 := h2_eq
      _ = (1 * 2 ^ 81129638414606681695789005143946) % 81129638414606681695789005143947 := h1_eq
      _ = (2 : Nat) ^ 81129638414606681695789005143946 % 81129638414606681695789005143947 := hs0
  rw [Nat.mod_eq_of_lt h7_lt] at hfin
  exact hfin.symm

private theorem pow_p106_sub : (2 : Nat) ^ 15563346 % 81129638414606681695789005143947 = 18355125535806279544654049708610 := by
  have h0 : (1 : Nat) < 81129638414606681695789005143947 := by decide
  have hb0 : (2 : Nat) % 81129638414606681695789005143947 = 2 := by rfl
  have hs0 : ((1 : Nat) * (2 : Nat) ^ 15563346) % 81129638414606681695789005143947 = 2 ^ 15563346 % 81129638414606681695789005143947 := by
    rw [Nat.one_mul, ← hb0, pow_mod_base]
  have ⟨h1_lt, h1_eq⟩ := pmStep_inv 16 2 15563346 81129638414606681695789005143947 1 (by decide) h0
  have h1_r : pmStep 16 2 15563346 81129638414606681695789005143947 1 = (47861664096745235197574273381602, 237, 7777421323563233663696144107153) := by rfl
  rw [h1_r] at h1_eq h1_lt
  have ⟨h2_lt, h2_eq⟩ := pmStep_inv 16 47861664096745235197574273381602 237 81129638414606681695789005143947 7777421323563233663696144107153 (by decide) h1_lt
  have h2_r : pmStep 16 47861664096745235197574273381602 237 81129638414606681695789005143947 7777421323563233663696144107153 = (6391404481989781594490200720053, 0, 18355125535806279544654049708610) := by rfl
  rw [h2_r] at h2_eq h2_lt
  have hfin : (18355125535806279544654049708610 : Nat) % 81129638414606681695789005143947 = (2 : Nat) ^ 15563346 % 81129638414606681695789005143947 := by
    calc (18355125535806279544654049708610 : Nat) % 81129638414606681695789005143947 = (18355125535806279544654049708610 * 6391404481989781594490200720053 ^ 0) % 81129638414606681695789005143947 := by rw [Nat.pow_zero, Nat.mul_one]
      _ = (7777421323563233663696144107153 * 47861664096745235197574273381602 ^ 237) % 81129638414606681695789005143947 := h2_eq
      _ = (1 * 2 ^ 15563346) % 81129638414606681695789005143947 := h1_eq
      _ = (2 : Nat) ^ 15563346 % 81129638414606681695789005143947 := hs0
  rw [Nat.mod_eq_of_lt h2_lt] at hfin
  exact hfin.symm

theorem pillar_v_pock_p106_is_prime : IsPrime p106 :=
  pillar_v_pock_pocklington_one p106 5212866077423626108151101 2 18355125535806279544654049708610 12799983154631235737790598292391 2895924377954113592905756657394
    (by decide) (by decide) prime_5212866077423626108151101
    ⟨15563346, by decide⟩ pow_p106_full pow_p106_sub (by rfl)

-- ---------------------------------------------------------------------------
-- Irreducibility of x^2 + 1 over F_{p_106} (no root & no linear factor)
-- ---------------------------------------------------------------------------
private theorem neg_one_pow_odd (p : Nat) (hp : 2 ≤ p) :
    ∀ m : Nat, (p - 1) ^ (2 * m + 1) % p = p - 1
  | 0 => by
    simp only [Nat.mul_zero, Nat.zero_add, Nat.pow_one]
    exact Nat.mod_eq_of_lt (by omega)
  | m + 1 => by
    have ih := neg_one_pow_odd p hp m
    have hsq : ((p - 1) * (p - 1)) % p = 1 := by
      have : (p - 1) * (p - 1) = p * (p - 2) + 1 := by
        have h1 : (p - 1) * (p - 1) + (p - 1) = (p - 1) * p := by
          calc (p - 1) * (p - 1) + (p - 1) = (p - 1) * ((p - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = (p - 1) * p := by rw [show (p - 1) + 1 = p by omega]
        have h2 : p * (p - 2) + 2 * p = p * p := by
          calc p * (p - 2) + 2 * p = p * ((p - 2) + 2) := by rw [Nat.mul_add, Nat.mul_comm 2 p]
            _ = p * p := by rw [show (p - 2) + 2 = p by omega]
        have h3 : (p - 1) * p + p = p * p := by
          calc (p - 1) * p + p = ((p - 1) + 1) * p := by rw [Nat.add_mul, Nat.one_mul]
            _ = p * p := by rw [show (p - 1) + 1 = p by omega]
        omega
      rw [this, Nat.add_mod, mul_mod_zero_l, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    have he : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [he, Nat.pow_add, Nat.mul_mod, ih, Nat.pow_two, hsq, Nat.mul_one, Nat.mod_eq_of_lt (by omega)]

theorem pillar_v_pock_x2_plus_1_no_root (x : Nat) (hx : x < p106) :
    (x * x + 1) % p106 ≠ 0 := by
  intro hroot
  have hp2 : 2 ≤ p106 := pillar_v_pock_p106_is_prime.1
  have hnd : ¬ (p106 ∣ x) := by
    intro hdx
    have h0 : x = 0 := by
      rcases hdx with ⟨k, rfl⟩
      cases k with
      | zero => rfl
      | succ k' =>
        have hle : p106 ≤ p106 * (k' + 1) := by
          calc p106 = p106 * 1 := (Nat.mul_one p106).symm
            _ ≤ p106 * (k' + 1) := Nat.mul_le_mul_left p106 (Nat.succ_pos k')
        omega
    subst h0
    have : (0 * 0 + 1) % p106 = 1 := by decide
    omega
  have hflt : x ^ (p106 - 1) % p106 = 1 := flt_pred p106 x pillar_v_pock_p106_is_prime hnd
  have hx2 : (x * x) % p106 = p106 - 1 := by
    have hadd := Nat.add_mod (x * x) 1 p106
    rw [hroot, Nat.mod_eq_of_lt (by omega : 1 < p106)] at hadd
    have hlt := Nat.mod_lt (x * x) (by omega : 0 < p106)
    by_cases hs : (x * x) % p106 + 1 < p106
    · rw [Nat.mod_eq_of_lt hs] at hadd; omega
    · omega
  have he : p106 - 1 = 2 * (2 * 20282409603651670423947251285986 + 1) := by rfl
  have hval : x ^ (p106 - 1) % p106 = p106 - 1 := by
    rw [he, Nat.pow_mul, Nat.pow_two, ← pow_mod_base (x * x) p106 (2 * 20282409603651670423947251285986 + 1), hx2,
        neg_one_pow_odd p106 hp2 20282409603651670423947251285986]
  rw [hval] at hflt
  have hp3 : 3 ≤ p106 := by decide
  omega

theorem pillar_v_pock_x2_plus_1_irred_linear (r : Nat) (hr : r < p106) :
    ¬ ∃ q : Nat, ∀ x : Nat, (x * x + 1) % p106 = ((x + r) * (x + q)) % p106 := by
  rintro ⟨q, hfac⟩
  let x0 : Nat := (p106 - r) % p106
  have hx0 : x0 < p106 := Nat.mod_lt _ (by decide)
  have hz : (x0 + r) % p106 = 0 := by
    change ((p106 - r) % p106 + r) % p106 = 0
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show p106 - r + r = p106 by omega, Nat.mod_self]
  have h0 : (x0 * x0 + 1) % p106 = 0 := by
    rw [hfac x0, Nat.mul_mod, hz, Nat.zero_mul, Nat.zero_mod]
  exact pillar_v_pock_x2_plus_1_no_root x0 hx0 h0

end PillarVPocklington
