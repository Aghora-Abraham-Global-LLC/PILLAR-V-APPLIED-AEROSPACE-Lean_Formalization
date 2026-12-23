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
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · rcases hx with ⟨_, ha⟩
    rcases hy with ⟨_, hb⟩
    simp only [Nat.zero_mul] at ha hb
    exact ⟨0, by omega⟩
  · rcases hx with ⟨a, ha⟩
    rcases hy with ⟨b, hb⟩
    have hab : b ≤ a := by
      by_cases hle : b ≤ a
      · exact hle
      · have hlt : d * a < d * b := Nat.mul_lt_mul_of_pos_left (by omega : a < b) hpos
        rw [ha, hb] at h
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
  exact ⟨k, by rw [Nat.mul_left_comm q2 q1 k, Nat.mul_assoc]⟩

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

private theorem hasDivFrom_append (n : Nat) :
    ∀ (f1 k f2 : Nat),
      hasDivFrom n k f1 = false →
      hasDivFrom n (k + f1) f2 = false →
      hasDivFrom n k (f1 + f2) = false
  | 0, k, f2, _, h2 => by
    simp only [Nat.add_zero, Nat.zero_add] at h2 ⊢
    exact h2
  | f1 + 1, k, f2, h1, h2 => by
    unfold hasDivFrom at h1
    have hsum : f1 + 1 + f2 = (f1 + f2) + 1 := by omega
    rw [hsum]; unfold hasDivFrom
    by_cases hgt : k * k > n
    · simp only [hgt, ite_true]
    · rw [ite_eq_right hgt] at h1 ⊢
      by_cases hm : n % k = 0
      · rw [ite_eq_left hm] at h1; cases h1
      · rw [ite_eq_right hm] at h1 ⊢
        exact hasDivFrom_append n f1 (k + 1) f2 h1 (by rwa [show k + 1 + f1 = k + (f1 + 1) by omega])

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

private theorem binom_zero_right : ∀ n : Nat, binom n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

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
      _ = (n + 1) * binom (n + 1) (k + 1) + 1 * binom (n + 1) (k + 1) := by
          rw [Nat.one_mul]; rfl
      _ = (n + 2) * binom (n + 1) (k + 1) := by
          rw [← Nat.add_mul]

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
    rw [← ih, Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((a + 1) ^ n) a, Nat.add_comm]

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
-- Non-recursive 1-bit modular exponentiation steps (zero maxRecDepth)
-- ---------------------------------------------------------------------------
private theorem pow_mod_base (b m : Nat) : ∀ e : Nat, (b % m) ^ e % m = b ^ e % m
  | 0 => rfl
  | e + 1 => by
    have ih := pow_mod_base b m e
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

private theorem pm_start (b e m : Nat) : (b ^ e) % m = (1 * b ^ e) % m :=
  congrArg (fun x => x % m) (Nat.one_mul (b ^ e)).symm

private theorem pm_even (b e m a k b2 : Nat) (he : e = 2 * k) (hb2 : (b * b) % m = b2) :
    (a * b ^ e) % m = (a * b2 ^ k) % m := by
  rw [he, Nat.pow_mul, Nat.pow_two, ← hb2]
  rw [Nat.mul_mod a ((b * b) ^ k) m, Nat.mul_mod a (((b * b) % m) ^ k) m, pow_mod_base (b * b) m k]

private theorem pm_odd (b e m a k b2 a2 : Nat)
    (he : e = 2 * k + 1) (hb2 : (b * b) % m = b2) (ha2 : (a * b) % m = a2) :
    (a * b ^ e) % m = (a2 * b2 ^ k) % m := by
  have he' : b ^ e = b * (b * b) ^ k := by
    rw [he, Nat.pow_succ, Nat.mul_comm, Nat.pow_mul, Nat.pow_two]
  rw [he', ← Nat.mul_assoc, ← hb2, ← ha2]
  rw [Nat.mul_mod (a * b) ((b * b) ^ k) m, Nat.mul_mod ((a * b) % m) (((b * b) % m) ^ k) m,
      Nat.mod_mod, pow_mod_base (b * b) m k]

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
-- Pocklington's Criterion (explicit n_pred and t — zero reduction overhead)
-- ---------------------------------------------------------------------------
private theorem pock_factor_dvd_pred (n n_pred q t a r d u v : Nat)
    (hn : 2 ≤ n) (hpred : n - 1 = n_pred) (hqt : n_pred = q * t)
    (hq : IsPrime q) (hd : IsPrime d) (hdn : d ∣ n)
    (hpow : a ^ n_pred % n = 1) (hr : a ^ t % n = r)
    (hbez : u * (r - 1) = v * n + 1) :
    q ∣ d - 1 := by
  have hpow_d : a ^ n_pred % d = 1 := by
    have := mod_mod_of_dvd d n (a ^ n_pred) hdn
    rw [hpow, Nat.mod_eq_of_lt (by have := hd.1; omega)] at this
    exact this.symm
  have hnd : ¬ (d ∣ a) := by
    intro hda
    have : d ∣ a ^ n_pred := by
      rcases show ∃ k, n_pred = k + 1 from ⟨n_pred - 1, by omega⟩ with ⟨k, hk⟩
      rw [hk, Nat.pow_succ]; exact dvd_mul_r d _ a hda
    have := Nat.mod_eq_zero_of_dvd this
    omega
  have hflt : a ^ (d - 1) % d = 1 := flt_pred d a hd hnd
  rcases pow_gcd_aux (n_pred + 1) (d - 1) n_pred a d (by omega) hd.1 hflt hpow_d with ⟨g, hgd, hgn, hpg⟩
  have hqg : q ∣ g := by
    by_cases h : q ∣ g
    · exact h
    · exfalso
      have hcop_gq : ∃ u' v' : Nat, u' * g = v' * q + 1 ∨ v' * q = u' * g + 1 := by
        rcases prime_coprime_of_not_dvd q g hq h with ⟨u', v', heq⟩
        exact ⟨v', u', heq.symm⟩
      have hgt : g ∣ t := dvd_mul_of_bezout g q t hcop_gq (by rwa [← hqt])
      rcases hgt with ⟨s, hs⟩
      have hpt_d : a ^ t % d = 1 := by
        rw [hs]; exact pow_mul_mod_one a g s d hpg hd.1
      have hmod_r : r % d = 1 := by
        rw [← hr, mod_mod_of_dvd d n _ hdn, hpt_d]
      have hd_r : d ∣ r - 1 := mod_eq_one_dvd_pred d r hmod_r
      exact not_dvd_of_bezout d (r - 1) n u v hd.1 hdn hbez hd_r
  exact Nat.dvd_trans hqg hgd

theorem pillar_v_pock_pocklington_one (n n_pred q t a r u v : Nat)
    (hn : 2 ≤ n) (hpred : n - 1 = n_pred) (hqt : n_pred = q * t)
    (hsq : n < q * q) (hq : IsPrime q)
    (hpow : a ^ n_pred % n = 1) (hr : a ^ t % n = r)
    (hbez : u * (r - 1) = v * n + 1) :
    IsPrime n := by
  rcases prime_or_small_prime_factor n hn with hp | ⟨d, hd, hdn, hdsq⟩
  · exact hp
  · exfalso
    have hq_dvd : q ∣ d - 1 :=
      pock_factor_dvd_pred n n_pred q t a r d u v hn hpred hqt hq hd hdn hpow hr hbez
    have hq_le : q ≤ d - 1 := Nat.le_of_dvd (by have := hd.1; omega) hq_dvd
    have hq_lt : q < d := by have := hd.1; omega
    have : q * q < d * d := Nat.mul_lt_mul_of_le_of_lt (by omega) hq_lt (by have := hd.1; omega)
    omega

theorem pillar_v_pock_pocklington_two (n n_pred q1 q2 t1 t2 a1 a2 r1 r2 u1 v1 u2 v2 : Nat)
    (hn : 2 ≤ n) (hpred : n - 1 = n_pred) (hqt1 : n_pred = q1 * t1) (hqt2 : n_pred = q2 * t2)
    (hsq : n < (q1 * q2) * (q1 * q2))
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hne : q1 ≠ q2)
    (hpow1 : a1 ^ n_pred % n = 1) (hpow2 : a2 ^ n_pred % n = 1)
    (hr1 : a1 ^ t1 % n = r1) (hr2 : a2 ^ t2 % n = r2)
    (hbez1 : u1 * (r1 - 1) = v1 * n + 1) (hbez2 : u2 * (r2 - 1) = v2 * n + 1) :
    IsPrime n := by
  rcases prime_or_small_prime_factor n hn with hp | ⟨d, hd, hdn, hdsq⟩
  · exact hp
  · exfalso
    have h1 := pock_factor_dvd_pred n n_pred q1 t1 a1 r1 d u1 v1 hn hpred hqt1 hq1 hd hdn hpow1 hr1 hbez1
    have h2 := pock_factor_dvd_pred n n_pred q2 t2 a2 r2 d u2 v2 hn hpred hqt2 hq2 hd hdn hpow2 hr2 hbez2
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

private theorem no_div_3433 : hasDivFrom 3433 2 60 = false := by
  have h0 : hasDivFrom 3433 2 20 = false := rfl
  have hc1 : hasDivFrom 3433 22 20 = false := rfl
  have ha1 : hasDivFrom 3433 2 40 = false := hasDivFrom_append 3433 20 2 20 h0 hc1
  have hc2 : hasDivFrom 3433 42 20 = false := rfl
  have ha2 : hasDivFrom 3433 2 60 = false := hasDivFrom_append 3433 40 2 20 ha1 hc2
  exact ha2

private theorem prime_3433 : IsPrime 3433 :=
  isPrime_of_hasDivFrom 3433 60 (by decide) no_div_3433 (by
    intro d hd
    by_cases h : d < 62
    · exact h
    · have := Nat.mul_le_mul (by omega : 62 ≤ d) (by omega : 62 ≤ d); omega)

private theorem no_div_5399 : hasDivFrom 5399 2 80 = false := by
  have h0 : hasDivFrom 5399 2 20 = false := rfl
  have hc1 : hasDivFrom 5399 22 20 = false := rfl
  have ha1 : hasDivFrom 5399 2 40 = false := hasDivFrom_append 5399 20 2 20 h0 hc1
  have hc2 : hasDivFrom 5399 42 20 = false := rfl
  have ha2 : hasDivFrom 5399 2 60 = false := hasDivFrom_append 5399 40 2 20 ha1 hc2
  have hc3 : hasDivFrom 5399 62 20 = false := rfl
  have ha3 : hasDivFrom 5399 2 80 = false := hasDivFrom_append 5399 60 2 20 ha2 hc3
  exact ha3

private theorem prime_5399 : IsPrime 5399 :=
  isPrime_of_hasDivFrom 5399 80 (by decide) no_div_5399 (by
    intro d hd
    by_cases h : d < 82
    · exact h
    · have := Nat.mul_le_mul (by omega : 82 ≤ d) (by omega : 82 ≤ d); omega)

private theorem pow_q2_full : (2 : Nat) ^ 75526 % 75527 = 1 := by
  calc (2 : Nat) ^ 75526 % 75527
      = (1 * (2 : Nat) ^ 75526) % 75527 := pm_start 2 75526 75527
    _ = (1 * 4 ^ 37763) % 75527 := pm_even 2 75526 75527 1 37763 4 rfl rfl
    _ = (4 * 16 ^ 18881) % 75527 := pm_odd 4 37763 75527 1 18881 16 4 rfl rfl rfl
    _ = (64 * 256 ^ 9440) % 75527 := pm_odd 16 18881 75527 4 9440 256 64 rfl rfl rfl
    _ = (64 * 65536 ^ 4720) % 75527 := pm_even 256 9440 75527 64 4720 65536 rfl rfl
    _ = (64 * 48914 ^ 2360) % 75527 := pm_even 65536 4720 75527 64 2360 48914 rfl rfl
    _ = (64 * 35090 ^ 1180) % 75527 := pm_even 48914 2360 75527 64 1180 35090 rfl rfl
    _ = (64 * 66946 ^ 590) % 75527 := pm_even 35090 1180 75527 64 590 66946 rfl rfl
    _ = (64 * 70263 ^ 295) % 75527 := pm_even 66946 590 75527 64 295 70263 rfl rfl
    _ = (40739 * 66814 ^ 147) % 75527 := pm_odd 70263 295 75527 64 147 66814 40739 rfl rfl rfl
    _ = (17993 * 11734 ^ 73) % 75527 := pm_odd 66814 147 75527 40739 73 11734 17993 rfl rfl rfl
    _ = (31897 * 1035 ^ 36) % 75527 := pm_odd 11734 73 75527 17993 36 1035 31897 rfl rfl rfl
    _ = (31897 * 13847 ^ 18) % 75527 := pm_even 1035 36 75527 31897 18 13847 rfl rfl
    _ = (31897 * 51883 ^ 9) % 75527 := pm_even 13847 18 75527 31897 9 51883 rfl rfl
    _ = (39954 * 63409 ^ 4) % 75527 := pm_odd 51883 9 75527 31897 4 63409 39954 rfl rfl rfl
    _ = (39954 * 21436 ^ 2) % 75527 := pm_even 63409 4 75527 39954 2 21436 rfl rfl
    _ = (39954 * 71355 ^ 1) % 75527 := pm_even 21436 2 75527 39954 1 71355 rfl rfl
    _ = (1 * 34374 ^ 0) % 75527 := pm_odd 71355 1 75527 39954 0 34374 1 rfl rfl rfl
    _ = 1 := by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 1 < 75527)]

private theorem pow_q2_sub : (2 : Nat) ^ 22 % 75527 = 40319 := by
  calc (2 : Nat) ^ 22 % 75527
      = (1 * (2 : Nat) ^ 22) % 75527 := pm_start 2 22 75527
    _ = (1 * 4 ^ 11) % 75527 := pm_even 2 22 75527 1 11 4 rfl rfl
    _ = (4 * 16 ^ 5) % 75527 := pm_odd 4 11 75527 1 5 16 4 rfl rfl rfl
    _ = (64 * 256 ^ 2) % 75527 := pm_odd 16 5 75527 4 2 256 64 rfl rfl rfl
    _ = (64 * 65536 ^ 1) % 75527 := pm_even 256 2 75527 64 1 65536 rfl rfl
    _ = (40319 * 48914 ^ 0) % 75527 := pm_odd 65536 1 75527 64 0 48914 40319 rfl rfl rfl
    _ = 40319 := by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 40319 < 75527)]

private theorem prime_75527 : IsPrime 75527 :=
  pillar_v_pock_pocklington_one 75527 75526 3433 22 2 40319 1227 655
    (by decide) rfl rfl (by decide) prime_3433 pow_q2_full pow_q2_sub rfl

private theorem pow_q3a_full : (2 : Nat) ^ 43223648938 % 43223648939 = 1 := by
  calc (2 : Nat) ^ 43223648938 % 43223648939
      = (1 * (2 : Nat) ^ 43223648938) % 43223648939 := pm_start 2 43223648938 43223648939
    _ = (1 * 4 ^ 21611824469) % 43223648939 := pm_even 2 43223648938 43223648939 1 21611824469 4 rfl rfl
    _ = (4 * 16 ^ 10805912234) % 43223648939 := pm_odd 4 21611824469 43223648939 1 10805912234 16 4 rfl rfl rfl
    _ = (4 * 256 ^ 5402956117) % 43223648939 := pm_even 16 10805912234 43223648939 4 5402956117 256 rfl rfl
    _ = (1024 * 65536 ^ 2701478058) % 43223648939 := pm_odd 256 5402956117 43223648939 4 2701478058 65536 1024 rfl rfl rfl
    _ = (1024 * 4294967296 ^ 1350739029) % 43223648939 := pm_even 65536 2701478058 43223648939 1024 1350739029 4294967296 rfl rfl
    _ = (32457968265 * 41494371051 ^ 675369514) % 43223648939 := pm_odd 4294967296 1350739029 43223648939 1024 675369514 41494371051 32457968265 rfl rfl rfl
    _ = (32457968265 * 12388633639 ^ 337684757) % 43223648939 := pm_even 41494371051 675369514 43223648939 32457968265 337684757 12388633639 rfl rfl
    _ = (20564778354 * 41419882109 ^ 168842378) % 43223648939 := pm_odd 12388633639 337684757 43223648939 32457968265 168842378 41419882109 20564778354 rfl rfl rfl
    _ = (20564778354 * 13055327364 ^ 84421189) % 43223648939 := pm_even 41419882109 168842378 43223648939 20564778354 84421189 13055327364 rfl rfl
    _ = (4912847722 * 33284496999 ^ 42210594) % 43223648939 := pm_odd 13055327364 84421189 43223648939 20564778354 42210594 33284496999 4912847722 rfl rfl rfl
    _ = (4912847722 * 24527365624 ^ 21105297) % 43223648939 := pm_even 33284496999 42210594 43223648939 4912847722 21105297 24527365624 rfl rfl
    _ = (32031106479 * 14914842688 ^ 10552648) % 43223648939 := pm_odd 24527365624 21105297 43223648939 4912847722 10552648 14914842688 32031106479 rfl rfl rfl
    _ = (32031106479 * 17111326510 ^ 5276324) % 43223648939 := pm_even 14914842688 10552648 43223648939 32031106479 5276324 17111326510 rfl rfl
    _ = (32031106479 * 33527279478 ^ 2638162) % 43223648939 := pm_even 17111326510 5276324 43223648939 32031106479 2638162 33527279478 rfl rfl
    _ = (32031106479 * 38731695202 ^ 1319081) % 43223648939 := pm_even 33527279478 2638162 43223648939 32031106479 1319081 38731695202 rfl rfl
    _ = (5400653908 * 8486956392 ^ 659540) % 43223648939 := pm_odd 38731695202 1319081 43223648939 32031106479 659540 8486956392 5400653908 rfl rfl rfl
    _ = (5400653908 * 41819266981 ^ 329770) % 43223648939 := pm_even 8486956392 659540 43223648939 5400653908 329770 41819266981 rfl rfl
    _ = (5400653908 * 23193035675 ^ 164885) % 43223648939 := pm_even 41819266981 329770 43223648939 5400653908 164885 23193035675 rfl rfl
    _ = (2945095135 * 8306212648 ^ 82442) % 43223648939 := pm_odd 23193035675 164885 43223648939 5400653908 82442 8306212648 2945095135 rfl rfl rfl
    _ = (2945095135 * 35112814289 ^ 41221) % 43223648939 := pm_even 8306212648 82442 43223648939 2945095135 41221 35112814289 rfl rfl
    _ = (9646302288 * 21958640013 ^ 20610) % 43223648939 := pm_odd 35112814289 41221 43223648939 2945095135 20610 21958640013 9646302288 rfl rfl rfl
    _ = (9646302288 * 33921269926 ^ 10305) % 43223648939 := pm_even 21958640013 20610 43223648939 9646302288 10305 33921269926 rfl rfl
    _ = (7610522335 * 120076091 ^ 5152) % 43223648939 := pm_odd 33921269926 10305 43223648939 9646302288 5152 120076091 7610522335 rfl rfl rfl
    _ = (7610522335 * 25382311234 ^ 2576) % 43223648939 := pm_even 120076091 5152 43223648939 7610522335 2576 25382311234 rfl rfl
    _ = (7610522335 * 25174906420 ^ 1288) % 43223648939 := pm_even 25382311234 2576 43223648939 7610522335 1288 25174906420 rfl rfl
    _ = (7610522335 * 40408180496 ^ 644) % 43223648939 := pm_even 25174906420 1288 43223648939 7610522335 644 40408180496 rfl rfl
    _ = (7610522335 * 31379437683 ^ 322) % 43223648939 := pm_even 40408180496 644 43223648939 7610522335 322 31379437683 rfl rfl
    _ = (7610522335 * 26617933856 ^ 161) % 43223648939 := pm_even 31379437683 322 43223648939 7610522335 161 26617933856 rfl rfl
    _ = (38998941380 * 26612529614 ^ 80) % 43223648939 := pm_odd 26617933856 161 43223648939 7610522335 80 26612529614 38998941380 rfl rfl rfl
    _ = (38998941380 * 4384270023 ^ 40) % 43223648939 := pm_even 26612529614 80 43223648939 38998941380 40 4384270023 rfl rfl
    _ = (38998941380 * 2147273265 ^ 20) % 43223648939 := pm_even 4384270023 40 43223648939 38998941380 20 2147273265 rfl rfl
    _ = (38998941380 * 2881473705 ^ 10) % 43223648939 := pm_even 2147273265 20 43223648939 38998941380 10 2881473705 rfl rfl
    _ = (38998941380 * 36712838632 ^ 5) % 43223648939 := pm_even 2881473705 10 43223648939 38998941380 5 36712838632 rfl rfl
    _ = (38587014426 * 37491139595 ^ 2) % 43223648939 := pm_odd 36712838632 5 43223648939 38998941380 2 37491139595 38587014426 rfl rfl rfl
    _ = (38587014426 * 3762566274 ^ 1) % 43223648939 := pm_even 37491139595 2 43223648939 38587014426 1 3762566274 rfl rfl
    _ = (1 * 32100465011 ^ 0) % 43223648939 := pm_odd 3762566274 1 43223648939 38587014426 0 32100465011 1 rfl rfl rfl
    _ = 1 := by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 1 < 43223648939)]

private theorem pow_q3a_sub : (2 : Nat) ^ 8005862 % 43223648939 = 11805669861 := by
  calc (2 : Nat) ^ 8005862 % 43223648939
      = (1 * (2 : Nat) ^ 8005862) % 43223648939 := pm_start 2 8005862 43223648939
    _ = (1 * 4 ^ 4002931) % 43223648939 := pm_even 2 8005862 43223648939 1 4002931 4 rfl rfl
    _ = (4 * 16 ^ 2001465) % 43223648939 := pm_odd 4 4002931 43223648939 1 2001465 16 4 rfl rfl rfl
    _ = (64 * 256 ^ 1000732) % 43223648939 := pm_odd 16 2001465 43223648939 4 1000732 256 64 rfl rfl rfl
    _ = (64 * 65536 ^ 500366) % 43223648939 := pm_even 256 1000732 43223648939 64 500366 65536 rfl rfl
    _ = (64 * 4294967296 ^ 250183) % 43223648939 := pm_even 65536 500366 43223648939 64 250183 4294967296 rfl rfl
    _ = (15536013310 * 41494371051 ^ 125091) % 43223648939 := pm_odd 4294967296 250183 43223648939 64 125091 41494371051 15536013310 rfl rfl rfl
    _ = (34084320480 * 12388633639 ^ 62545) % 43223648939 := pm_odd 41494371051 125091 43223648939 15536013310 62545 12388633639 34084320480 rfl rfl rfl
    _ = (35863924891 * 41419882109 ^ 31272) % 43223648939 := pm_odd 12388633639 62545 43223648939 34084320480 31272 41419882109 35863924891 rfl rfl rfl
    _ = (35863924891 * 13055327364 ^ 15636) % 43223648939 := pm_even 41419882109 31272 43223648939 35863924891 15636 13055327364 rfl rfl
    _ = (35863924891 * 33284496999 ^ 7818) % 43223648939 := pm_even 13055327364 15636 43223648939 35863924891 7818 33284496999 rfl rfl
    _ = (35863924891 * 24527365624 ^ 3909) % 43223648939 := pm_even 33284496999 7818 43223648939 35863924891 3909 24527365624 rfl rfl
    _ = (23582206622 * 14914842688 ^ 1954) % 43223648939 := pm_odd 24527365624 3909 43223648939 35863924891 1954 14914842688 23582206622 rfl rfl rfl
    _ = (23582206622 * 17111326510 ^ 977) % 43223648939 := pm_even 14914842688 1954 43223648939 23582206622 977 17111326510 rfl rfl
    _ = (36736829227 * 33527279478 ^ 488) % 43223648939 := pm_odd 17111326510 977 43223648939 23582206622 488 33527279478 36736829227 rfl rfl rfl
    _ = (36736829227 * 38731695202 ^ 244) % 43223648939 := pm_even 33527279478 488 43223648939 36736829227 244 38731695202 rfl rfl
    _ = (36736829227 * 8486956392 ^ 122) % 43223648939 := pm_even 38731695202 244 43223648939 36736829227 122 8486956392 rfl rfl
    _ = (36736829227 * 41819266981 ^ 61) % 43223648939 := pm_even 8486956392 122 43223648939 36736829227 61 41819266981 rfl rfl
    _ = (21233352672 * 23193035675 ^ 30) % 43223648939 := pm_odd 41819266981 61 43223648939 36736829227 30 23193035675 21233352672 rfl rfl rfl
    _ = (21233352672 * 8306212648 ^ 15) % 43223648939 := pm_even 23193035675 30 43223648939 21233352672 15 8306212648 rfl rfl
    _ = (37400048299 * 35112814289 ^ 7) % 43223648939 := pm_odd 8306212648 15 43223648939 21233352672 7 35112814289 37400048299 rfl rfl rfl
    _ = (20127128487 * 21958640013 ^ 3) % 43223648939 := pm_odd 35112814289 7 43223648939 37400048299 3 21958640013 20127128487 rfl rfl rfl
    _ = (2703704104 * 33921269926 ^ 1) % 43223648939 := pm_odd 21958640013 3 43223648939 20127128487 1 33921269926 2703704104 rfl rfl rfl
    _ = (11805669861 * 120076091 ^ 0) % 43223648939 := pm_odd 33921269926 1 43223648939 2703704104 0 120076091 11805669861 rfl rfl rfl
    _ = 11805669861 := by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 11805669861 < 43223648939)]

private theorem pow_q3b_full : (2 : Nat) ^ 43223648938 % 43223648939 = 1 := by
  calc (2 : Nat) ^ 43223648938 % 43223648939
      = (1 * (2 : Nat) ^ 43223648938) % 43223648939 := pm_start 2 43223648938 43223648939
    _ = (1 * 4 ^ 21611824469) % 43223648939 := pm_even 2 43223648938 43223648939 1 21611824469 4 rfl rfl
    _ = (4 * 16 ^ 10805912234) % 43223648939 := pm_odd 4 21611824469 43223648939 1 10805912234 16 4 rfl rfl rfl
    _ = (4 * 256 ^ 5402956117) % 43223648939 := pm_even 16 10805912234 43223648939 4 5402956117 256 rfl rfl
    _ = (1024 * 65536 ^ 2701478058) % 43223648939 := pm_odd 256 5402956117 43223648939 4 2701478058 65536 1024 rfl rfl rfl
    _ = (1024 * 4294967296 ^ 1350739029) % 43223648939 := pm_even 65536 2701478058 43223648939 1024 1350739029 4294967296 rfl rfl
    _ = (32457968265 * 41494371051 ^ 675369514) % 43223648939 := pm_odd 4294967296 1350739029 43223648939 1024 675369514 41494371051 32457968265 rfl rfl rfl
    _ = (32457968265 * 12388633639 ^ 337684757) % 43223648939 := pm_even 41494371051 675369514 43223648939 32457968265 337684757 12388633639 rfl rfl
    _ = (20564778354 * 41419882109 ^ 168842378) % 43223648939 := pm_odd 12388633639 337684757 43223648939 32457968265 168842378 41419882109 20564778354 rfl rfl rfl
    _ = (20564778354 * 13055327364 ^ 84421189) % 43223648939 := pm_even 41419882109 168842378 43223648939 20564778354 84421189 13055327364 rfl rfl
    _ = (4912847722 * 33284496999 ^ 42210594) % 43223648939 := pm_odd 13055327364 84421189 43223648939 20564778354 42210594 33284496999 4912847722 rfl rfl rfl
    _ = (4912847722 * 24527365624 ^ 21105297) % 43223648939 := pm_even 33284496999 42210594 43223648939 4912847722 21105297 24527365624 rfl rfl
    _ = (32031106479 * 14914842688 ^ 10552648) % 43223648939 := pm_odd 24527365624 21105297 43223648939 4912847722 10552648 14914842688 32031106479 rfl rfl rfl
    _ = (32031106479 * 17111326510 ^ 5276324) % 43223648939 := pm_even 14914842688 10552648 43223648939 32031106479 5276324 17111326510 rfl rfl
    _ = (32031106479 * 33527279478 ^ 2638162) % 43223648939 := pm_even 17111326510 5276324 43223648939 32031106479 2638162 33527279478 rfl rfl
    _ = (32031106479 * 38731695202 ^ 1319081) % 43223648939 := pm_even 33527279478 2638162 43223648939 32031106479 1319081 38731695202 rfl rfl
    _ = (5400653908 * 8486956392 ^ 659540) % 43223648939 := pm_odd 38731695202 1319081 43223648939 32031106479 659540 8486956392 5400653908 rfl rfl rfl
    _ = (5400653908 * 41819266981 ^ 329770) % 43223648939 := pm_even 8486956392 659540 43223648939 5400653908 329770 41819266981 rfl rfl
    _ = (5400653908 * 23193035675 ^ 164885) % 43223648939 := pm_even 41819266981 329770 43223648939 5400653908 164885 23193035675 rfl rfl
    _ = (2945095135 * 8306212648 ^ 82442) % 43223648939 := pm_odd 23193035675 164885 43223648939 5400653908 82442 8306212648 2945095135 rfl rfl rfl
    _ = (2945095135 * 35112814289 ^ 41221) % 43223648939 := pm_even 8306212648 82442 43223648939 2945095135 41221 35112814289 rfl rfl
    _ = (9646302288 * 21958640013 ^ 20610) % 43223648939 := pm_odd 35112814289 41221 43223648939 2945095135 20610 21958640013 9646302288 rfl rfl rfl
    _ = (9646302288 * 33921269926 ^ 10305) % 43223648939 := pm_even 21958640013 20610 43223648939 9646302288 10305 33921269926 rfl rfl
    _ = (7610522335 * 120076091 ^ 5152) % 43223648939 := pm_odd 33921269926 10305 43223648939 9646302288 5152 120076091 7610522335 rfl rfl rfl
    _ = (7610522335 * 25382311234 ^ 2576) % 43223648939 := pm_even 120076091 5152 43223648939 7610522335 2576 25382311234 rfl rfl
    _ = (7610522335 * 25174906420 ^ 1288) % 43223648939 := pm_even 25382311234 2576 43223648939 7610522335 1288 25174906420 rfl rfl
    _ = (7610522335 * 40408180496 ^ 644) % 43223648939 := pm_even 25174906420 1288 43223648939 7610522335 644 40408180496 rfl rfl
    _ = (7610522335 * 31379437683 ^ 322) % 43223648939 := pm_even 40408180496 644 43223648939 7610522335 322 31379437683 rfl rfl
    _ = (7610522335 * 26617933856 ^ 161) % 43223648939 := pm_even 31379437683 322 43223648939 7610522335 161 26617933856 rfl rfl
    _ = (38998941380 * 26612529614 ^ 80) % 43223648939 := pm_odd 26617933856 161 43223648939 7610522335 80 26612529614 38998941380 rfl rfl rfl
    _ = (38998941380 * 4384270023 ^ 40) % 43223648939 := pm_even 26612529614 80 43223648939 38998941380 40 4384270023 rfl rfl
    _ = (38998941380 * 2147273265 ^ 20) % 43223648939 := pm_even 4384270023 40 43223648939 38998941380 20 2147273265 rfl rfl
    _ = (38998941380 * 2881473705 ^ 10) % 43223648939 := pm_even 2147273265 20 43223648939 38998941380 10 2881473705 rfl rfl
    _ = (38998941380 * 36712838632 ^ 5) % 43223648939 := pm_even 2881473705 10 43223648939 38998941380 5 36712838632 rfl rfl
    _ = (38587014426 * 37491139595 ^ 2) % 43223648939 := pm_odd 36712838632 5 43223648939 38998941380 2 37491139595 38587014426 rfl rfl rfl
    _ = (38587014426 * 3762566274 ^ 1) % 43223648939 := pm_even 37491139595 2 43223648939 38587014426 1 3762566274 rfl rfl
    _ = (1 * 32100465011 ^ 0) % 43223648939 := pm_odd 3762566274 1 43223648939 38587014426 0 32100465011 1 rfl rfl rfl
    _ = 1 := by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 1 < 43223648939)]

private theorem pow_q3b_sub : (2 : Nat) ^ 572294 % 43223648939 = 16071633261 := by
  calc (2 : Nat) ^ 572294 % 43223648939
      = (1 * (2 : Nat) ^ 572294) % 43223648939 := pm_start 2 572294 43223648939
    _ = (1 * 4 ^ 286147) % 43223648939 := pm_even 2 572294 43223648939 1 286147 4 rfl rfl
    _ = (4 * 16 ^ 143073) % 43223648939 := pm_odd 4 286147 43223648939 1 143073 16 4 rfl rfl rfl
    _ = (64 * 256 ^ 71536) % 43223648939 := pm_odd 16 143073 43223648939 4 71536 256 64 rfl rfl rfl
    _ = (64 * 65536 ^ 35768) % 43223648939 := pm_even 256 71536 43223648939 64 35768 65536 rfl rfl
    _ = (64 * 4294967296 ^ 17884) % 43223648939 := pm_even 65536 35768 43223648939 64 17884 4294967296 rfl rfl
    _ = (64 * 41494371051 ^ 8942) % 43223648939 := pm_even 4294967296 17884 43223648939 64 8942 41494371051 rfl rfl
    _ = (64 * 12388633639 ^ 4471) % 43223648939 := pm_even 41494371051 8942 43223648939 64 4471 12388633639 rfl rfl
    _ = (14846871994 * 41419882109 ^ 2235) % 43223648939 := pm_odd 12388633639 4471 43223648939 64 2235 41419882109 14846871994 rfl rfl rfl
    _ = (41779542771 * 13055327364 ^ 1117) % 43223648939 := pm_odd 41419882109 2235 43223648939 14846871994 1117 13055327364 41779542771 rfl rfl rfl
    _ = (17414193355 * 33284496999 ^ 558) % 43223648939 := pm_odd 13055327364 1117 43223648939 41779542771 558 33284496999 17414193355 rfl rfl rfl
    _ = (17414193355 * 24527365624 ^ 279) % 43223648939 := pm_even 33284496999 558 43223648939 17414193355 279 24527365624 rfl rfl
    _ = (30674597538 * 14914842688 ^ 139) % 43223648939 := pm_odd 24527365624 279 43223648939 17414193355 139 14914842688 30674597538 rfl rfl rfl
    _ = (9075459114 * 17111326510 ^ 69) % 43223648939 := pm_odd 14914842688 139 43223648939 30674597538 69 17111326510 9075459114 rfl rfl rfl
    _ = (5908471833 * 33527279478 ^ 34) % 43223648939 := pm_odd 17111326510 69 43223648939 9075459114 34 33527279478 5908471833 rfl rfl rfl
    _ = (5908471833 * 38731695202 ^ 17) % 43223648939 := pm_even 33527279478 34 43223648939 5908471833 17 38731695202 rfl rfl
    _ = (16654939489 * 8486956392 ^ 8) % 43223648939 := pm_odd 38731695202 17 43223648939 5908471833 8 8486956392 16654939489 rfl rfl rfl
    _ = (16654939489 * 41819266981 ^ 4) % 43223648939 := pm_even 8486956392 8 43223648939 16654939489 4 41819266981 rfl rfl
    _ = (16654939489 * 23193035675 ^ 2) % 43223648939 := pm_even 41819266981 4 43223648939 16654939489 2 23193035675 rfl rfl
    _ = (16654939489 * 8306212648 ^ 1) % 43223648939 := pm_even 23193035675 2 43223648939 16654939489 1 8306212648 rfl rfl
    _ = (16071633261 * 35112814289 ^ 0) % 43223648939 := pm_odd 8306212648 1 43223648939 16654939489 0 35112814289 16071633261 rfl rfl rfl
    _ = 16071633261 := by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 16071633261 < 43223648939)]

private theorem prime_43223648939 : IsPrime 43223648939 :=
  pillar_v_pock_pocklington_two 43223648939 43223648938 5399 75527 8005862 572294
    2 2 11805669861 16071633261 12408679398 3389181061 2238360953 832278561
    (by decide) rfl rfl rfl (by decide) prime_5399 prime_75527 (by decide)
    pow_q3a_full pow_q3b_full pow_q3a_sub pow_q3b_sub rfl rfl

private theorem pow_q4_full : (2 : Nat) ^ 2939208127852 % 2939208127853 = 1 := by
  calc (2 : Nat) ^ 2939208127852 % 2939208127853
      = (1 * (2 : Nat) ^ 2939208127852) % 2939208127853 := pm_start 2 2939208127852 2939208127853
    _ = (1 * 4 ^ 1469604063926) % 2939208127853 := pm_even 2 2939208127852 2939208127853 1 1469604063926 4 rfl rfl
    _ = (1 * 16 ^ 734802031963) % 2939208127853 := pm_even 4 1469604063926 2939208127853 1 734802031963 16 rfl rfl
    _ = (16 * 256 ^ 367401015981) % 2939208127853 := pm_odd 16 734802031963 2939208127853 1 367401015981 256 16 rfl rfl rfl
    _ = (4096 * 65536 ^ 183700507990) % 2939208127853 := pm_odd 256 367401015981 2939208127853 16 183700507990 65536 4096 rfl rfl rfl
    _ = (4096 * 4294967296 ^ 91850253995) % 2939208127853 := pm_even 65536 183700507990 2939208127853 4096 91850253995 4294967296 rfl rfl
    _ = (2896145405151 * 516948233287 ^ 45925126997) % 2939208127853 := pm_odd 4294967296 91850253995 2939208127853 4096 45925126997 516948233287 2896145405151 rfl rfl rfl
    _ = (402928004360 * 1223553434022 ^ 22962563498) % 2939208127853 := pm_odd 516948233287 45925126997 2939208127853 2896145405151 22962563498 1223553434022 402928004360 rfl rfl rfl
    _ = (402928004360 * 1866364519894 ^ 11481281749) % 2939208127853 := pm_even 1223553434022 22962563498 2939208127853 402928004360 11481281749 1866364519894 rfl rfl
    _ = (160059459101 * 1031739960514 ^ 5740640874) % 2939208127853 := pm_odd 1866364519894 11481281749 2939208127853 402928004360 5740640874 1031739960514 160059459101 rfl rfl rfl
    _ = (160059459101 * 754053382738 ^ 2870320437) % 2939208127853 := pm_even 1031739960514 5740640874 2939208127853 160059459101 2870320437 754053382738 rfl rfl
    _ = (552602924594 * 2070015962956 ^ 1435160218) % 2939208127853 := pm_odd 754053382738 2870320437 2939208127853 160059459101 1435160218 2070015962956 552602924594 rfl rfl rfl
    _ = (552602924594 * 47754286320 ^ 717580109) % 2939208127853 := pm_even 2070015962956 1435160218 2939208127853 552602924594 717580109 47754286320 rfl rfl
    _ = (1015891216319 * 240554415360 ^ 358790054) % 2939208127853 := pm_odd 47754286320 717580109 2939208127853 552602924594 358790054 240554415360 1015891216319 rfl rfl rfl
    _ = (1015891216319 * 1435610312461 ^ 179395027) % 2939208127853 := pm_even 240554415360 358790054 2939208127853 1015891216319 179395027 1435610312461 rfl rfl
    _ = (2667843788775 * 137962825188 ^ 89697513) % 2939208127853 := pm_odd 1435610312461 179395027 2939208127853 1015891216319 89697513 137962825188 2667843788775 rfl rfl rfl
    _ = (444737947648 * 981596324501 ^ 44848756) % 2939208127853 := pm_odd 137962825188 89697513 2939208127853 2667843788775 44848756 981596324501 444737947648 rfl rfl rfl
    _ = (444737947648 * 868901706842 ^ 22424378) % 2939208127853 := pm_even 981596324501 44848756 2939208127853 444737947648 22424378 868901706842 rfl rfl
    _ = (444737947648 * 1713624741657 ^ 11212189) % 2939208127853 := pm_even 868901706842 22424378 2939208127853 444737947648 11212189 1713624741657 rfl rfl
    _ = (1447432637202 * 1248824412537 ^ 5606094) % 2939208127853 := pm_odd 1713624741657 11212189 2939208127853 444737947648 5606094 1248824412537 1447432637202 rfl rfl rfl
    _ = (1447432637202 * 2796550174006 ^ 2803047) % 2939208127853 := pm_even 1248824412537 5606094 2939208127853 1447432637202 2803047 2796550174006 rfl rfl
    _ = (2660328317872 * 587246054200 ^ 1401523) % 2939208127853 := pm_odd 2796550174006 2803047 2939208127853 1447432637202 1401523 587246054200 2660328317872 rfl rfl rfl
    _ = (1079276343248 * 1267904087162 ^ 700761) % 2939208127853 := pm_odd 587246054200 1401523 2939208127853 2660328317872 700761 1267904087162 1079276343248 rfl rfl rfl
    _ = (906247123374 * 2602987712314 ^ 350380) % 2939208127853 := pm_odd 1267904087162 700761 2939208127853 1079276343248 350380 2602987712314 906247123374 rfl rfl rfl
    _ = (906247123374 * 2145920267762 ^ 175190) % 2939208127853 := pm_even 2602987712314 350380 2939208127853 906247123374 175190 2145920267762 rfl rfl
    _ = (906247123374 * 260186373151 ^ 87595) % 2939208127853 := pm_even 2145920267762 175190 2939208127853 906247123374 87595 260186373151 rfl rfl
    _ = (892600362112 * 2451436722231 ^ 43797) % 2939208127853 := pm_odd 260186373151 87595 2939208127853 906247123374 43797 2451436722231 892600362112 rfl rfl rfl
    _ = (2834170364385 * 1511334977302 ^ 21898) % 2939208127853 := pm_odd 2451436722231 43797 2939208127853 892600362112 21898 1511334977302 2834170364385 rfl rfl rfl
    _ = (2834170364385 * 957296615565 ^ 10949) % 2939208127853 := pm_even 1511334977302 21898 2939208127853 2834170364385 10949 957296615565 rfl rfl
    _ = (2751265010668 * 1506989779521 ^ 5474) % 2939208127853 := pm_odd 957296615565 10949 2939208127853 2834170364385 5474 1506989779521 2751265010668 rfl rfl rfl
    _ = (2751265010668 * 1377806574971 ^ 2737) % 2939208127853 := pm_even 1506989779521 5474 2939208127853 2751265010668 2737 1377806574971 rfl rfl
    _ = (1983088109845 * 1049426081660 ^ 1368) % 2939208127853 := pm_odd 1377806574971 2737 2939208127853 2751265010668 1368 1049426081660 1983088109845 rfl rfl rfl
    _ = (1983088109845 * 2758817490820 ^ 684) % 2939208127853 := pm_even 1049426081660 1368 2939208127853 1983088109845 684 2758817490820 rfl rfl
    _ = (1983088109845 * 2020152395168 ^ 342) % 2939208127853 := pm_even 2758817490820 684 2939208127853 1983088109845 342 2020152395168 rfl rfl
    _ = (1983088109845 * 2077112073648 ^ 171) % 2939208127853 := pm_even 2020152395168 342 2939208127853 1983088109845 171 2077112073648 rfl rfl
    _ = (2746462489288 * 1496934686687 ^ 85) % 2939208127853 := pm_odd 2077112073648 171 2939208127853 1983088109845 85 1496934686687 2746462489288 rfl rfl rfl
    _ = (2125073489908 * 1751503761516 ^ 42) % 2939208127853 := pm_odd 1496934686687 85 2939208127853 2746462489288 42 1751503761516 2125073489908 rfl rfl rfl
    _ = (2125073489908 * 2817828642718 ^ 21) % 2939208127853 := pm_even 1751503761516 42 2939208127853 2125073489908 21 2817828642718 rfl rfl
    _ = (2647213449039 * 879537500396 ^ 10) % 2939208127853 := pm_odd 2817828642718 21 2939208127853 2125073489908 10 879537500396 2647213449039 rfl rfl rfl
    _ = (2647213449039 * 1832442816288 ^ 5) % 2939208127853 := pm_even 879537500396 10 2939208127853 2647213449039 5 1832442816288 rfl rfl
    _ = (2597539293695 * 1328620740091 ^ 2) % 2939208127853 := pm_odd 1832442816288 5 2939208127853 2647213449039 2 1328620740091 2597539293695 rfl rfl rfl
    _ = (2597539293695 * 1512399285428 ^ 1) % 2939208127853 := pm_even 1328620740091 2 2939208127853 2597539293695 1 1512399285428 rfl rfl
    _ = (1 * 2183293366478 ^ 0) % 2939208127853 := pm_odd 1512399285428 1 2939208127853 2597539293695 0 2183293366478 1 rfl rfl rfl
    _ = 1 := by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 1 < 2939208127853)]

private theorem pow_q4_sub : (2 : Nat) ^ 68 % 2939208127853 = 2392755476886 := by
  calc (2 : Nat) ^ 68 % 2939208127853
      = (1 * (2 : Nat) ^ 68) % 2939208127853 := pm_start 2 68 2939208127853
    _ = (1 * 4 ^ 34) % 2939208127853 := pm_even 2 68 2939208127853 1 34 4 rfl rfl
    _ = (1 * 16 ^ 17) % 2939208127853 := pm_even 4 34 2939208127853 1 17 16 rfl rfl
    _ = (16 * 256 ^ 8) % 2939208127853 := pm_odd 16 17 2939208127853 1 8 256 16 rfl rfl rfl
    _ = (16 * 65536 ^ 4) % 2939208127853 := pm_even 256 8 2939208127853 16 4 65536 rfl rfl
    _ = (16 * 4294967296 ^ 2) % 2939208127853 := pm_even 65536 4 2939208127853 16 2 4294967296 rfl rfl
    _ = (16 * 516948233287 ^ 1) % 2939208127853 := pm_even 4294967296 2 2939208127853 16 1 516948233287 rfl rfl
    _ = (2392755476886 * 1223553434022 ^ 0) % 2939208127853 := pm_odd 516948233287 1 2939208127853 16 0 1223553434022 2392755476886 rfl rfl rfl
    _ = 2392755476886 := by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 2392755476886 < 2939208127853)]

private theorem prime_2939208127853 : IsPrime 2939208127853 :=
  pillar_v_pock_pocklington_one 2939208127853 2939208127852 43223648939 68 2 2392755476886 24402903830 19865956833
    (by decide) rfl rfl (by decide) prime_43223648939 pow_q4_full pow_q4_sub rfl

private theorem pow_q5_full : (2 : Nat) ^ 387975472876596 % 387975472876597 = 1 := by
  calc (2 : Nat) ^ 387975472876596 % 387975472876597
      = (1 * (2 : Nat) ^ 387975472876596) % 387975472876597 := pm_start 2 387975472876596 387975472876597
    _ = (1 * 4 ^ 193987736438298) % 387975472876597 := pm_even 2 387975472876596 387975472876597 1 193987736438298 4 rfl rfl
    _ = (1 * 16 ^ 96993868219149) % 387975472876597 := pm_even 4 193987736438298 387975472876597 1 96993868219149 16 rfl rfl
    _ = (16 * 256 ^ 48496934109574) % 387975472876597 := pm_odd 16 96993868219149 387975472876597 1 48496934109574 256 16 rfl rfl rfl
    _ = (16 * 65536 ^ 24248467054787) % 387975472876597 := pm_even 256 48496934109574 387975472876597 16 24248467054787 65536 rfl rfl
    _ = (1048576 * 4294967296 ^ 12124233527393) % 387975472876597 := pm_odd 65536 24248467054787 387975472876597 16 12124233527393 4294967296 1048576 rfl rfl rfl
    _ = (235869425727929 * 62240318870654 ^ 6062116763696) % 387975472876597 := pm_odd 4294967296 12124233527393 387975472876597 1048576 6062116763696 62240318870654 235869425727929 rfl rfl rfl
    _ = (235869425727929 * 112363086449428 ^ 3031058381848) % 387975472876597 := pm_even 62240318870654 6062116763696 387975472876597 235869425727929 3031058381848 112363086449428 rfl rfl
    _ = (235869425727929 * 42445403672842 ^ 1515529190924) % 387975472876597 := pm_even 112363086449428 3031058381848 387975472876597 235869425727929 1515529190924 42445403672842 rfl rfl
    _ = (235869425727929 * 35223290801428 ^ 757764595462) % 387975472876597 := pm_even 42445403672842 1515529190924 387975472876597 235869425727929 757764595462 35223290801428 rfl rfl
    _ = (235869425727929 * 371472998802412 ^ 378882297731) % 387975472876597 := pm_even 35223290801428 757764595462 387975472876597 235869425727929 378882297731 371472998802412 rfl rfl
    _ = (166534455086263 * 358438232093170 ^ 189441148865) % 387975472876597 := pm_odd 371472998802412 378882297731 387975472876597 235869425727929 189441148865 358438232093170 166534455086263 rfl rfl rfl
    _ = (84224092549772 * 33722193120439 ^ 94720574432) % 387975472876597 := pm_odd 358438232093170 189441148865 387975472876597 166534455086263 94720574432 33722193120439 84224092549772 rfl rfl rfl
    _ = (84224092549772 * 316331625964817 ^ 47360287216) % 387975472876597 := pm_even 33722193120439 94720574432 387975472876597 84224092549772 47360287216 316331625964817 rfl rfl
    _ = (84224092549772 * 91287647649818 ^ 23680143608) % 387975472876597 := pm_even 316331625964817 47360287216 387975472876597 84224092549772 23680143608 91287647649818 rfl rfl
    _ = (84224092549772 * 146108002075420 ^ 11840071804) % 387975472876597 := pm_even 91287647649818 23680143608 387975472876597 84224092549772 11840071804 146108002075420 rfl rfl
    _ = (84224092549772 * 360418161560668 ^ 5920035902) % 387975472876597 := pm_even 146108002075420 11840071804 387975472876597 84224092549772 5920035902 360418161560668 rfl rfl
    _ = (84224092549772 * 94907449379533 ^ 2960017951) % 387975472876597 := pm_even 360418161560668 5920035902 387975472876597 84224092549772 2960017951 94907449379533 rfl rfl
    _ = (883270338707 * 118192219081051 ^ 1480008975) % 387975472876597 := pm_odd 94907449379533 2960017951 387975472876597 84224092549772 1480008975 118192219081051 883270338707 rfl rfl rfl
    _ = (19268221196401 * 160403946212998 ^ 740004487) % 387975472876597 := pm_odd 118192219081051 1480008975 387975472876597 883270338707 740004487 160403946212998 19268221196401 rfl rfl rfl
    _ = (358679711588853 * 162468384190909 ^ 370002243) % 387975472876597 := pm_odd 160403946212998 740004487 387975472876597 19268221196401 370002243 162468384190909 358679711588853 rfl rfl rfl
    _ = (252842312318614 * 330650694646068 ^ 185001121) % 387975472876597 := pm_odd 162468384190909 370002243 387975472876597 358679711588853 185001121 330650694646068 252842312318614 rfl rfl rfl
    _ = (85002968029949 * 108227683877316 ^ 92500560) % 387975472876597 := pm_odd 330650694646068 185001121 387975472876597 252842312318614 92500560 108227683877316 85002968029949 rfl rfl rfl
    _ = (85002968029949 * 115610263134696 ^ 46250280) % 387975472876597 := pm_even 108227683877316 92500560 387975472876597 85002968029949 46250280 115610263134696 rfl rfl
    _ = (85002968029949 * 296634680462527 ^ 23125140) % 387975472876597 := pm_even 115610263134696 46250280 387975472876597 85002968029949 23125140 296634680462527 rfl rfl
    _ = (85002968029949 * 374623380331511 ^ 11562570) % 387975472876597 := pm_even 296634680462527 23125140 387975472876597 85002968029949 11562570 374623380331511 rfl rfl
    _ = (85002968029949 * 169760888058386 ^ 5781285) % 387975472876597 := pm_even 374623380331511 11562570 387975472876597 85002968029949 5781285 169760888058386 rfl rfl
    _ = (144755217082311 * 56383065935092 ^ 2890642) % 387975472876597 := pm_odd 169760888058386 5781285 387975472876597 85002968029949 2890642 56383065935092 144755217082311 rfl rfl rfl
    _ = (144755217082311 * 14808178179767 ^ 1445321) % 387975472876597 := pm_even 56383065935092 2890642 387975472876597 144755217082311 1445321 14808178179767 rfl rfl
    _ = (7604792414788 * 373731322164642 ^ 722660) % 387975472876597 := pm_odd 14808178179767 1445321 387975472876597 144755217082311 722660 373731322164642 7604792414788 rfl rfl rfl
    _ = (7604792414788 * 194597058602953 ^ 361330) % 387975472876597 := pm_even 373731322164642 722660 387975472876597 7604792414788 361330 194597058602953 rfl rfl
    _ = (7604792414788 * 180464698831892 ^ 180665) % 387975472876597 := pm_even 194597058602953 361330 387975472876597 7604792414788 180665 180464698831892 rfl rfl
    _ = (174655079088308 * 325139338213872 ^ 90332) % 387975472876597 := pm_odd 180464698831892 180665 387975472876597 7604792414788 90332 325139338213872 174655079088308 rfl rfl rfl
    _ = (174655079088308 * 252798181686931 ^ 45166) % 387975472876597 := pm_even 325139338213872 90332 387975472876597 174655079088308 45166 252798181686931 rfl rfl
    _ = (174655079088308 * 268972600607071 ^ 22583) % 387975472876597 := pm_even 252798181686931 45166 387975472876597 174655079088308 22583 268972600607071 rfl rfl
    _ = (252283588848258 * 334159936061984 ^ 11291) % 387975472876597 := pm_odd 268972600607071 22583 387975472876597 174655079088308 11291 334159936061984 252283588848258 rfl rfl rfl
    _ = (264401760680800 * 274950773082072 ^ 5645) % 387975472876597 := pm_odd 334159936061984 11291 387975472876597 252283588848258 5645 274950773082072 264401760680800 rfl rfl rfl
    _ = (90331839956888 * 258980247380776 ^ 2822) % 387975472876597 := pm_odd 274950773082072 5645 387975472876597 264401760680800 2822 258980247380776 90331839956888 rfl rfl rfl
    _ = (90331839956888 * 89325343196555 ^ 1411) % 387975472876597 := pm_even 258980247380776 2822 387975472876597 90331839956888 1411 89325343196555 rfl rfl
    _ = (329763477731546 * 39690020999250 ^ 705) % 387975472876597 := pm_odd 89325343196555 1411 387975472876597 90331839956888 705 39690020999250 329763477731546 rfl rfl rfl
    _ = (59598988413874 * 182642088648947 ^ 352) % 387975472876597 := pm_odd 39690020999250 705 387975472876597 329763477731546 352 182642088648947 59598988413874 rfl rfl rfl
    _ = (59598988413874 * 19014907249374 ^ 176) % 387975472876597 := pm_even 182642088648947 352 387975472876597 59598988413874 176 19014907249374 rfl rfl
    _ = (59598988413874 * 198595103818019 ^ 88) % 387975472876597 := pm_even 19014907249374 176 387975472876597 59598988413874 88 198595103818019 rfl rfl
    _ = (59598988413874 * 238231337589591 ^ 44) % 387975472876597 := pm_even 198595103818019 88 387975472876597 59598988413874 44 238231337589591 rfl rfl
    _ = (59598988413874 * 136215791751963 ^ 22) % 387975472876597 := pm_even 238231337589591 44 387975472876597 59598988413874 22 136215791751963 rfl rfl
    _ = (59598988413874 * 214377377134611 ^ 11) % 387975472876597 := pm_even 136215791751963 22 387975472876597 59598988413874 11 214377377134611 rfl rfl
    _ = (319050416243247 * 91917133638282 ^ 5) % 387975472876597 := pm_odd 214377377134611 11 387975472876597 59598988413874 5 91917133638282 319050416243247 rfl rfl rfl
    _ = (26175211937804 * 267367755536069 ^ 2) % 387975472876597 := pm_odd 91917133638282 5 387975472876597 319050416243247 2 267367755536069 26175211937804 rfl rfl rfl
    _ = (26175211937804 * 325264357447080 ^ 1) % 387975472876597 := pm_even 267367755536069 2 387975472876597 26175211937804 1 325264357447080 rfl rfl
    _ = (1 * 24315995224026 ^ 0) % 387975472876597 := pm_odd 325264357447080 1 387975472876597 26175211937804 0 24315995224026 1 rfl rfl rfl
    _ = 1 := by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 1 < 387975472876597)]

private theorem pow_q5_sub : (2 : Nat) ^ 132 % 387975472876597 = 245907491684460 := by
  calc (2 : Nat) ^ 132 % 387975472876597
      = (1 * (2 : Nat) ^ 132) % 387975472876597 := pm_start 2 132 387975472876597
    _ = (1 * 4 ^ 66) % 387975472876597 := pm_even 2 132 387975472876597 1 66 4 rfl rfl
    _ = (1 * 16 ^ 33) % 387975472876597 := pm_even 4 66 387975472876597 1 33 16 rfl rfl
    _ = (16 * 256 ^ 16) % 387975472876597 := pm_odd 16 33 387975472876597 1 16 256 16 rfl rfl rfl
    _ = (16 * 65536 ^ 8) % 387975472876597 := pm_even 256 16 387975472876597 16 8 65536 rfl rfl
    _ = (16 * 4294967296 ^ 4) % 387975472876597 := pm_even 65536 8 387975472876597 16 4 4294967296 rfl rfl
    _ = (16 * 62240318870654 ^ 2) % 387975472876597 := pm_even 4294967296 4 387975472876597 16 2 62240318870654 rfl rfl
    _ = (16 * 112363086449428 ^ 1) % 387975472876597 := pm_even 62240318870654 2 387975472876597 16 1 112363086449428 rfl rfl
    _ = (245907491684460 * 42445403672842 ^ 0) % 387975472876597 := pm_odd 112363086449428 1 387975472876597 16 0 42445403672842 245907491684460 rfl rfl rfl
    _ = 245907491684460 := by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 245907491684460 < 387975472876597)]

private theorem prime_387975472876597 : IsPrime 387975472876597 :=
  pillar_v_pock_pocklington_one 387975472876597 387975472876596 2939208127853 132 2 245907491684460 281413469155326 178366121479589
    (by decide) rfl rfl (by decide) prime_2939208127853 pow_q5_full pow_q5_sub rfl

private theorem pow_q6_full : (2 : Nat) ^ 2132313198929777112 % 2132313198929777113 = 1 := by
  calc (2 : Nat) ^ 2132313198929777112 % 2132313198929777113
      = (1 * (2 : Nat) ^ 2132313198929777112) % 2132313198929777113 := pm_start 2 2132313198929777112 2132313198929777113
    _ = (1 * 4 ^ 1066156599464888556) % 2132313198929777113 := pm_even 2 2132313198929777112 2132313198929777113 1 1066156599464888556 4 rfl rfl
    _ = (1 * 16 ^ 533078299732444278) % 2132313198929777113 := pm_even 4 1066156599464888556 2132313198929777113 1 533078299732444278 16 rfl rfl
    _ = (1 * 256 ^ 266539149866222139) % 2132313198929777113 := pm_even 16 533078299732444278 2132313198929777113 1 266539149866222139 256 rfl rfl
    _ = (256 * 65536 ^ 133269574933111069) % 2132313198929777113 := pm_odd 256 266539149866222139 2132313198929777113 1 133269574933111069 65536 256 rfl rfl rfl
    _ = (16777216 * 4294967296 ^ 66634787466555534) % 2132313198929777113 := pm_odd 65536 133269574933111069 2132313198929777113 256 66634787466555534 4294967296 16777216 rfl rfl rfl
    _ = (16777216 * 1388238482271334712 ^ 33317393733277767) % 2132313198929777113 := pm_even 4294967296 66634787466555534 2132313198929777113 16777216 33317393733277767 1388238482271334712 rfl rfl
    _ = (1707451355795850330 * 65277899309056 ^ 16658696866638883) % 2132313198929777113 := pm_odd 1388238482271334712 33317393733277767 2132313198929777113 16777216 16658696866638883 65277899309056 1707451355795850330 rfl rfl rfl
    _ = (3875542586868736 * 676948319840674712 ^ 8329348433319441) % 2132313198929777113 := pm_odd 65277899309056 16658696866638883 2132313198929777113 1707451355795850330 8329348433319441 676948319840674712 3875542586868736 rfl rfl rfl
    _ = (586231455865703159 * 1532257503123594767 ^ 4164674216659720) % 2132313198929777113 := pm_odd 676948319840674712 8329348433319441 2132313198929777113 3875542586868736 4164674216659720 1532257503123594767 586231455865703159 rfl rfl rfl
    _ = (586231455865703159 * 1827080935907091373 ^ 2082337108329860) % 2132313198929777113 := pm_even 1532257503123594767 4164674216659720 2132313198929777113 586231455865703159 2082337108329860 1827080935907091373 rfl rfl
    _ = (586231455865703159 * 1261837488959063946 ^ 1041168554164930) % 2132313198929777113 := pm_even 1827080935907091373 2082337108329860 2132313198929777113 586231455865703159 1041168554164930 1261837488959063946 rfl rfl
    _ = (586231455865703159 * 1779163868581078608 ^ 520584277082465) % 2132313198929777113 := pm_even 1261837488959063946 1041168554164930 2132313198929777113 586231455865703159 520584277082465 1779163868581078608 rfl rfl
    _ = (1322247786032288748 * 1200185557954495269 ^ 260292138541232) % 2132313198929777113 := pm_odd 1779163868581078608 520584277082465 2132313198929777113 586231455865703159 260292138541232 1200185557954495269 1322247786032288748 rfl rfl rfl
    _ = (1322247786032288748 * 62096171245963153 ^ 130146069270616) % 2132313198929777113 := pm_even 1200185557954495269 260292138541232 2132313198929777113 1322247786032288748 130146069270616 62096171245963153 rfl rfl
    _ = (1322247786032288748 * 1511389051695919243 ^ 65073034635308) % 2132313198929777113 := pm_even 62096171245963153 130146069270616 2132313198929777113 1322247786032288748 65073034635308 1511389051695919243 rfl rfl
    _ = (1322247786032288748 * 688530891888685669 ^ 32536517317654) % 2132313198929777113 := pm_even 1511389051695919243 65073034635308 2132313198929777113 1322247786032288748 32536517317654 688530891888685669 rfl rfl
    _ = (1322247786032288748 * 1578608034417741810 ^ 16268258658827) % 2132313198929777113 := pm_even 688530891888685669 32536517317654 2132313198929777113 1322247786032288748 16268258658827 1578608034417741810 rfl rfl
    _ = (1769892325224164503 * 1525305480153128607 ^ 8134129329413) % 2132313198929777113 := pm_odd 1578608034417741810 16268258658827 2132313198929777113 1322247786032288748 8134129329413 1525305480153128607 1769892325224164503 rfl rfl rfl
    _ = (24794455464439173 * 1250037968011335839 ^ 4067064664706) % 2132313198929777113 := pm_odd 1525305480153128607 8134129329413 2132313198929777113 1769892325224164503 4067064664706 1250037968011335839 24794455464439173 rfl rfl rfl
    _ = (24794455464439173 * 1153643854032597009 ^ 2033532332353) % 2132313198929777113 := pm_even 1250037968011335839 4067064664706 2132313198929777113 24794455464439173 2033532332353 1153643854032597009 rfl rfl
    _ = (1151680930362760900 * 873108200886403425 ^ 1016766166176) % 2132313198929777113 := pm_odd 1153643854032597009 2033532332353 2132313198929777113 24794455464439173 1016766166176 873108200886403425 1151680930362760900 rfl rfl rfl
    _ = (1151680930362760900 * 983145027990104574 ^ 508383083088) % 2132313198929777113 := pm_even 873108200886403425 1016766166176 2132313198929777113 1151680930362760900 508383083088 983145027990104574 rfl rfl
    _ = (1151680930362760900 * 894438671218284613 ^ 254191541544) % 2132313198929777113 := pm_even 983145027990104574 508383083088 2132313198929777113 1151680930362760900 254191541544 894438671218284613 rfl rfl
    _ = (1151680930362760900 * 591709831474118610 ^ 127095770772) % 2132313198929777113 := pm_even 894438671218284613 254191541544 2132313198929777113 1151680930362760900 127095770772 591709831474118610 rfl rfl
    _ = (1151680930362760900 * 809169617296929084 ^ 63547885386) % 2132313198929777113 := pm_even 591709831474118610 127095770772 2132313198929777113 1151680930362760900 63547885386 809169617296929084 rfl rfl
    _ = (1151680930362760900 * 201968162425074526 ^ 31773942693) % 2132313198929777113 := pm_even 809169617296929084 63547885386 2132313198929777113 1151680930362760900 31773942693 201968162425074526 rfl rfl
    _ = (1359239637152996099 * 469610155320537526 ^ 15886971346) % 2132313198929777113 := pm_odd 201968162425074526 31773942693 2132313198929777113 1151680930362760900 15886971346 469610155320537526 1359239637152996099 rfl rfl rfl
    _ = (1359239637152996099 * 1386473441097091750 ^ 7943485673) % 2132313198929777113 := pm_even 469610155320537526 15886971346 2132313198929777113 1359239637152996099 7943485673 1386473441097091750 rfl rfl
    _ = (82677877954367590 * 1890198659117783798 ^ 3971742836) % 2132313198929777113 := pm_odd 1386473441097091750 7943485673 2132313198929777113 1359239637152996099 3971742836 1890198659117783798 82677877954367590 rfl rfl rfl
    _ = (82677877954367590 * 1656159448969412394 ^ 1985871418) % 2132313198929777113 := pm_even 1890198659117783798 3971742836 2132313198929777113 82677877954367590 1985871418 1656159448969412394 rfl rfl
    _ = (82677877954367590 * 144907391841720196 ^ 992935709) % 2132313198929777113 := pm_even 1656159448969412394 1985871418 2132313198929777113 82677877954367590 992935709 144907391841720196 rfl rfl
    _ = (1822934412910386973 * 1972512469606420604 ^ 496467854) % 2132313198929777113 := pm_odd 144907391841720196 992935709 2132313198929777113 82677877954367590 496467854 1972512469606420604 1822934412910386973 rfl rfl rfl
    _ = (1822934412910386973 * 1172688826552232197 ^ 248233927) % 2132313198929777113 := pm_even 1972512469606420604 496467854 2132313198929777113 1822934412910386973 248233927 1172688826552232197 rfl rfl
    _ = (783182475928802084 * 2037648759800371615 ^ 124116963) % 2132313198929777113 := pm_odd 1172688826552232197 248233927 2132313198929777113 1822934412910386973 124116963 2037648759800371615 783182475928802084 rfl rfl rfl
    _ = (753620710582648499 * 1028242257097370754 ^ 62058481) % 2132313198929777113 := pm_odd 2037648759800371615 124116963 2132313198929777113 783182475928802084 62058481 1028242257097370754 753620710582648499 rfl rfl rfl
    _ = (515794489052784696 * 2957337473320061 ^ 31029240) % 2132313198929777113 := pm_odd 1028242257097370754 62058481 2132313198929777113 753620710582648499 31029240 2957337473320061 515794489052784696 rfl rfl rfl
    _ = (515794489052784696 * 1503620460858531371 ^ 15514620) % 2132313198929777113 := pm_even 2957337473320061 31029240 2132313198929777113 515794489052784696 15514620 1503620460858531371 rfl rfl
    _ = (515794489052784696 * 1246740918503862925 ^ 7757310) % 2132313198929777113 := pm_even 1503620460858531371 15514620 2132313198929777113 515794489052784696 7757310 1246740918503862925 rfl rfl
    _ = (515794489052784696 * 456158276635151981 ^ 3878655) % 2132313198929777113 := pm_even 1246740918503862925 7757310 2132313198929777113 515794489052784696 3878655 456158276635151981 rfl rfl
    _ = (1365749814100033868 * 302750668662835057 ^ 1939327) % 2132313198929777113 := pm_odd 456158276635151981 3878655 2132313198929777113 515794489052784696 1939327 302750668662835057 1365749814100033868 rfl rfl rfl
    _ = (1014277737394035259 * 1480224085764387490 ^ 969663) % 2132313198929777113 := pm_odd 302750668662835057 1939327 2132313198929777113 1365749814100033868 969663 1480224085764387490 1014277737394035259 rfl rfl rfl
    _ = (548486561273861154 * 358553293430278450 ^ 484831) % 2132313198929777113 := pm_odd 1480224085764387490 969663 2132313198929777113 1014277737394035259 484831 358553293430278450 548486561273861154 rfl rfl rfl
    _ = (81654567218182192 * 1076848247742135919 ^ 242415) % 2132313198929777113 := pm_odd 358553293430278450 484831 2132313198929777113 548486561273861154 242415 1076848247742135919 81654567218182192 rfl rfl rfl
    _ = (1514813324210493433 * 880467947810421995 ^ 121207) % 2132313198929777113 := pm_odd 1076848247742135919 242415 2132313198929777113 81654567218182192 121207 880467947810421995 1514813324210493433 rfl rfl rfl
    _ = (1384619789570120190 * 448266870426309727 ^ 60603) % 2132313198929777113 := pm_odd 880467947810421995 121207 2132313198929777113 1514813324210493433 60603 448266870426309727 1384619789570120190 rfl rfl rfl
    _ = (1063986349898157752 * 1306820534846600594 ^ 30301) % 2132313198929777113 := pm_odd 448266870426309727 60603 2132313198929777113 1384619789570120190 30301 1306820534846600594 1063986349898157752 rfl rfl rfl
    _ = (386241999556564254 * 298940982702524963 ^ 15150) % 2132313198929777113 := pm_odd 1306820534846600594 30301 2132313198929777113 1063986349898157752 15150 298940982702524963 386241999556564254 rfl rfl rfl
    _ = (386241999556564254 * 1574151896040122981 ^ 7575) % 2132313198929777113 := pm_even 298940982702524963 15150 2132313198929777113 386241999556564254 7575 1574151896040122981 rfl rfl
    _ = (1638763571399828124 * 1450757376869003641 ^ 3787) % 2132313198929777113 := pm_odd 1574151896040122981 7575 2132313198929777113 386241999556564254 3787 1450757376869003641 1638763571399828124 rfl rfl rfl
    _ = (37902167571626326 * 219671092243970582 ^ 1893) % 2132313198929777113 := pm_odd 1450757376869003641 3787 2132313198929777113 1638763571399828124 1893 219671092243970582 37902167571626326 rfl rfl rfl
    _ = (1073302970023608122 * 724659867440993695 ^ 946) % 2132313198929777113 := pm_odd 219671092243970582 1893 2132313198929777113 37902167571626326 946 724659867440993695 1073302970023608122 rfl rfl rfl
    _ = (1073302970023608122 * 1064583252044801856 ^ 473) % 2132313198929777113 := pm_even 724659867440993695 946 2132313198929777113 1073302970023608122 473 1064583252044801856 rfl rfl
    _ = (631364580744027525 * 2017375017989465268 ^ 236) % 2132313198929777113 := pm_odd 1064583252044801856 473 2132313198929777113 1073302970023608122 236 2017375017989465268 631364580744027525 rfl rfl rfl
    _ = (631364580744027525 * 34895568387263906 ^ 118) % 2132313198929777113 := pm_even 2017375017989465268 236 2132313198929777113 631364580744027525 118 34895568387263906 rfl rfl
    _ = (631364580744027525 * 91776542502432632 ^ 59) % 2132313198929777113 := pm_even 34895568387263906 118 2132313198929777113 631364580744027525 59 91776542502432632 rfl rfl
    _ = (2006283308160457552 * 595861835583730900 ^ 29) % 2132313198929777113 := pm_odd 91776542502432632 59 2132313198929777113 631364580744027525 29 595861835583730900 2006283308160457552 rfl rfl rfl
    _ = (1750882422814911994 * 1747075169996894170 ^ 14) % 2132313198929777113 := pm_odd 595861835583730900 29 2132313198929777113 2006283308160457552 14 1747075169996894170 1750882422814911994 rfl rfl rfl
    _ = (1750882422814911994 * 59134901339603461 ^ 7) % 2132313198929777113 := pm_even 1747075169996894170 14 2132313198929777113 1750882422814911994 7 59134901339603461 rfl rfl
    _ = (1159021857356269801 * 2119714986265390474 ^ 3) % 2132313198929777113 := pm_odd 59134901339603461 7 2132313198929777113 1750882422814911994 3 2119714986265390474 1159021857356269801 rfl rfl rfl
    _ = (642847937505848069 * 1977496850407109305 ^ 1) % 2132313198929777113 := pm_odd 2119714986265390474 3 2132313198929777113 1159021857356269801 1 1977496850407109305 642847937505848069 rfl rfl rfl
    _ = (1 * 1112566817947337944 ^ 0) % 2132313198929777113 := pm_odd 1977496850407109305 1 2132313198929777113 642847937505848069 0 1112566817947337944 1 rfl rfl rfl
    _ = 1 := by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 1 < 2132313198929777113)]

private theorem pow_q6_sub : (2 : Nat) ^ 5496 % 2132313198929777113 = 479365982081186394 := by
  calc (2 : Nat) ^ 5496 % 2132313198929777113
      = (1 * (2 : Nat) ^ 5496) % 2132313198929777113 := pm_start 2 5496 2132313198929777113
    _ = (1 * 4 ^ 2748) % 2132313198929777113 := pm_even 2 5496 2132313198929777113 1 2748 4 rfl rfl
    _ = (1 * 16 ^ 1374) % 2132313198929777113 := pm_even 4 2748 2132313198929777113 1 1374 16 rfl rfl
    _ = (1 * 256 ^ 687) % 2132313198929777113 := pm_even 16 1374 2132313198929777113 1 687 256 rfl rfl
    _ = (256 * 65536 ^ 343) % 2132313198929777113 := pm_odd 256 687 2132313198929777113 1 343 65536 256 rfl rfl rfl
    _ = (16777216 * 4294967296 ^ 171) % 2132313198929777113 := pm_odd 65536 343 2132313198929777113 256 171 4294967296 16777216 rfl rfl rfl
    _ = (72057594037927936 * 1388238482271334712 ^ 85) % 2132313198929777113 := pm_odd 4294967296 171 2132313198929777113 16777216 85 1388238482271334712 72057594037927936 rfl rfl rfl
    _ = (254991794176 * 65277899309056 ^ 42) % 2132313198929777113 := pm_odd 1388238482271334712 85 2132313198929777113 72057594037927936 42 65277899309056 254991794176 rfl rfl rfl
    _ = (254991794176 * 676948319840674712 ^ 21) % 2132313198929777113 := pm_even 65277899309056 42 2132313198929777113 254991794176 21 676948319840674712 rfl rfl
    _ = (1903898684145777066 * 1532257503123594767 ^ 10) % 2132313198929777113 := pm_odd 676948319840674712 21 2132313198929777113 254991794176 10 1532257503123594767 1903898684145777066 rfl rfl rfl
    _ = (1903898684145777066 * 1827080935907091373 ^ 5) % 2132313198929777113 := pm_even 1532257503123594767 10 2132313198929777113 1903898684145777066 5 1827080935907091373 rfl rfl
    _ = (872984387029871900 * 1261837488959063946 ^ 2) % 2132313198929777113 := pm_odd 1827080935907091373 5 2132313198929777113 1903898684145777066 2 1261837488959063946 872984387029871900 rfl rfl rfl
    _ = (872984387029871900 * 1779163868581078608 ^ 1) % 2132313198929777113 := pm_even 1261837488959063946 2 2132313198929777113 872984387029871900 1 1779163868581078608 rfl rfl
    _ = (479365982081186394 * 1200185557954495269 ^ 0) % 2132313198929777113 := pm_odd 1779163868581078608 1 2132313198929777113 872984387029871900 0 1200185557954495269 479365982081186394 rfl rfl rfl
    _ = 479365982081186394 := by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 479365982081186394 < 2132313198929777113)]

private theorem prime_2132313198929777113 : IsPrime 2132313198929777113 :=
  pillar_v_pock_pocklington_one 2132313198929777113 2132313198929777112 387975472876597 5496 2 479365982081186394 884351002416006035 198811219191628458
    (by decide) rfl rfl (by decide) prime_387975472876597 pow_q6_full pow_q6_sub rfl

private theorem pow_q7_full : (2 : Nat) ^ 5212866077423626108151100 % 5212866077423626108151101 = 1 := by
  calc (2 : Nat) ^ 5212866077423626108151100 % 5212866077423626108151101
      = (1 * (2 : Nat) ^ 5212866077423626108151100) % 5212866077423626108151101 := pm_start 2 5212866077423626108151100 5212866077423626108151101
    _ = (1 * 4 ^ 2606433038711813054075550) % 5212866077423626108151101 := pm_even 2 5212866077423626108151100 5212866077423626108151101 1 2606433038711813054075550 4 rfl rfl
    _ = (1 * 16 ^ 1303216519355906527037775) % 5212866077423626108151101 := pm_even 4 2606433038711813054075550 5212866077423626108151101 1 1303216519355906527037775 16 rfl rfl
    _ = (16 * 256 ^ 651608259677953263518887) % 5212866077423626108151101 := pm_odd 16 1303216519355906527037775 5212866077423626108151101 1 651608259677953263518887 256 16 rfl rfl rfl
    _ = (4096 * 65536 ^ 325804129838976631759443) % 5212866077423626108151101 := pm_odd 256 651608259677953263518887 5212866077423626108151101 16 325804129838976631759443 65536 4096 rfl rfl rfl
    _ = (268435456 * 4294967296 ^ 162902064919488315879721) % 5212866077423626108151101 := pm_odd 65536 325804129838976631759443 5212866077423626108151101 4096 162902064919488315879721 4294967296 268435456 rfl rfl rfl
    _ = (1152921504606846976 * 18446744073709551616 ^ 81451032459744157939860) % 5212866077423626108151101 := pm_odd 4294967296 162902064919488315879721 5212866077423626108151101 268435456 81451032459744157939860 18446744073709551616 1152921504606846976 rfl rfl rfl
    _ = (1152921504606846976 * 494927872 ^ 40725516229872078969930) % 5212866077423626108151101 := pm_even 18446744073709551616 81451032459744157939860 5212866077423626108151101 1152921504606846976 40725516229872078969930 494927872 rfl rfl
    _ = (1152921504606846976 * 244953598482448384 ^ 20362758114936039484965) % 5212866077423626108151101 := pm_even 494927872 40725516229872078969930 5212866077423626108151101 1152921504606846976 20362758114936039484965 244953598482448384 rfl rfl
    _ = (410758 * 1970733183811153571491563 ^ 10181379057468019742482) % 5212866077423626108151101 := pm_odd 244953598482448384 20362758114936039484965 5212866077423626108151101 1152921504606846976 10181379057468019742482 1970733183811153571491563 410758 rfl rfl rfl
    _ = (410758 * 3893702858155886513012704 ^ 5090689528734009871241) % 5212866077423626108151101 := pm_even 1970733183811153571491563 10181379057468019742482 5212866077423626108151101 410758 5090689528734009871241 3893702858155886513012704 rfl rfl
    _ = (4944529975482444124820721 * 1543378603315001843868640 ^ 2545344764367004935620) % 5212866077423626108151101 := pm_odd 3893702858155886513012704 5090689528734009871241 5212866077423626108151101 410758 2545344764367004935620 1543378603315001843868640 4944529975482444124820721 rfl rfl rfl
    _ = (4944529975482444124820721 * 3563942007607846210700378 ^ 1272672382183502467810) % 5212866077423626108151101 := pm_even 1543378603315001843868640 2545344764367004935620 5212866077423626108151101 4944529975482444124820721 1272672382183502467810 3563942007607846210700378 rfl rfl
    _ = (4944529975482444124820721 * 908889716521239228811335 ^ 636336191091751233905) % 5212866077423626108151101 := pm_even 3563942007607846210700378 1272672382183502467810 5212866077423626108151101 4944529975482444124820721 636336191091751233905 908889716521239228811335 rfl rfl
    _ = (3944686887259154120168558 * 1799757897234094925342399 ^ 318168095545875616952) % 5212866077423626108151101 := pm_odd 908889716521239228811335 636336191091751233905 5212866077423626108151101 4944529975482444124820721 318168095545875616952 1799757897234094925342399 3944686887259154120168558 rfl rfl rfl
    _ = (3944686887259154120168558 * 4587618501430948379123 ^ 159084047772937808476) % 5212866077423626108151101 := pm_even 1799757897234094925342399 318168095545875616952 5212866077423626108151101 3944686887259154120168558 159084047772937808476 4587618501430948379123 rfl rfl
    _ = (3944686887259154120168558 * 801660927252657099777704 ^ 79542023886468904238) % 5212866077423626108151101 := pm_even 4587618501430948379123 159084047772937808476 5212866077423626108151101 3944686887259154120168558 79542023886468904238 801660927252657099777704 rfl rfl
    _ = (3944686887259154120168558 * 3783740925355557440111175 ^ 39771011943234452119) % 5212866077423626108151101 := pm_even 801660927252657099777704 79542023886468904238 5212866077423626108151101 3944686887259154120168558 39771011943234452119 3783740925355557440111175 rfl rfl
    _ = (1200040699251647319097460 * 1390132620474247673038406 ^ 19885505971617226059) % 5212866077423626108151101 := pm_odd 3783740925355557440111175 39771011943234452119 5212866077423626108151101 3944686887259154120168558 19885505971617226059 1390132620474247673038406 1200040699251647319097460 rfl rfl rfl
    _ = (1367249681628662425004111 * 2628542028199664157993480 ^ 9942752985808613029) % 5212866077423626108151101 := pm_odd 1390132620474247673038406 19885505971617226059 5212866077423626108151101 1200040699251647319097460 9942752985808613029 2628542028199664157993480 1367249681628662425004111 rfl rfl rfl
    _ = (1151666806754421571626229 * 4619596315084563965781124 ^ 4971376492904306514) % 5212866077423626108151101 := pm_odd 2628542028199664157993480 9942752985808613029 5212866077423626108151101 1367249681628662425004111 4971376492904306514 4619596315084563965781124 1151666806754421571626229 rfl rfl rfl
    _ = (1151666806754421571626229 * 4750414033246752257026282 ^ 2485688246452153257) % 5212866077423626108151101 := pm_even 4619596315084563965781124 4971376492904306514 5212866077423626108151101 1151666806754421571626229 2485688246452153257 4750414033246752257026282 rfl rfl
    _ = (1419192179789181169369439 * 3672316753927052751287165 ^ 1242844123226076628) % 5212866077423626108151101 := pm_odd 4750414033246752257026282 2485688246452153257 5212866077423626108151101 1151666806754421571626229 1242844123226076628 3672316753927052751287165 1419192179789181169369439 rfl rfl rfl
    _ = (1419192179789181169369439 * 2301732492805824383509861 ^ 621422061613038314) % 5212866077423626108151101 := pm_even 3672316753927052751287165 1242844123226076628 5212866077423626108151101 1419192179789181169369439 621422061613038314 2301732492805824383509861 rfl rfl
    _ = (1419192179789181169369439 * 2503517483961641197400627 ^ 310711030806519157) % 5212866077423626108151101 := pm_even 2301732492805824383509861 621422061613038314 5212866077423626108151101 1419192179789181169369439 310711030806519157 2503517483961641197400627 rfl rfl
    _ = (1953653898581192805970975 * 3050976346062078957540764 ^ 155355515403259578) % 5212866077423626108151101 := pm_odd 2503517483961641197400627 310711030806519157 5212866077423626108151101 1419192179789181169369439 155355515403259578 3050976346062078957540764 1953653898581192805970975 rfl rfl rfl
    _ = (1953653898581192805970975 * 3359356975757234975658016 ^ 77677757701629789) % 5212866077423626108151101 := pm_even 3050976346062078957540764 155355515403259578 5212866077423626108151101 1953653898581192805970975 77677757701629789 3359356975757234975658016 rfl rfl
    _ = (2003745813397165572923283 * 1833708319129705305163039 ^ 38838878850814894) % 5212866077423626108151101 := pm_odd 3359356975757234975658016 77677757701629789 5212866077423626108151101 1953653898581192805970975 38838878850814894 1833708319129705305163039 2003745813397165572923283 rfl rfl rfl
    _ = (2003745813397165572923283 * 4701118048288231519301071 ^ 19419439425407447) % 5212866077423626108151101 := pm_even 1833708319129705305163039 38838878850814894 5212866077423626108151101 2003745813397165572923283 19419439425407447 4701118048288231519301071 rfl rfl
    _ = (2045843832085573953613456 * 2918277795379342538622528 ^ 9709719712703723) % 5212866077423626108151101 := pm_odd 4701118048288231519301071 19419439425407447 5212866077423626108151101 2003745813397165572923283 9709719712703723 2918277795379342538622528 2045843832085573953613456 rfl rfl rfl
    _ = (3156478545738009077812950 * 1743075833688619911184822 ^ 4854859856351861) % 5212866077423626108151101 := pm_odd 2918277795379342538622528 9709719712703723 5212866077423626108151101 2045843832085573953613456 4854859856351861 1743075833688619911184822 3156478545738009077812950 rfl rfl rfl
    _ = (275787323158245872751069 * 2750237587520458223912316 ^ 2427429928175930) % 5212866077423626108151101 := pm_odd 1743075833688619911184822 4854859856351861 5212866077423626108151101 3156478545738009077812950 2427429928175930 2750237587520458223912316 275787323158245872751069 rfl rfl rfl
    _ = (275787323158245872751069 * 2300773933102776059282689 ^ 1213714964087965) % 5212866077423626108151101 := pm_even 2750237587520458223912316 2427429928175930 5212866077423626108151101 275787323158245872751069 1213714964087965 2300773933102776059282689 rfl rfl
    _ = (1404731500638837635644849 * 1712992943454914277917421 ^ 606857482043982) % 5212866077423626108151101 := pm_odd 2300773933102776059282689 1213714964087965 5212866077423626108151101 275787323158245872751069 606857482043982 1712992943454914277917421 1404731500638837635644849 rfl rfl rfl
    _ = (1404731500638837635644849 * 1680618771096880277766162 ^ 303428741021991) % 5212866077423626108151101 := pm_even 1712992943454914277917421 606857482043982 5212866077423626108151101 1404731500638837635644849 303428741021991 1680618771096880277766162 rfl rfl
    _ = (3845191511340132820650665 * 1202509150245465400383676 ^ 151714370510995) % 5212866077423626108151101 := pm_odd 1680618771096880277766162 303428741021991 5212866077423626108151101 1404731500638837635644849 151714370510995 1202509150245465400383676 3845191511340132820650665 rfl rfl rfl
    _ = (944173373361625090982343 * 4102421159920834668122154 ^ 75857185255497) % 5212866077423626108151101 := pm_odd 1202509150245465400383676 151714370510995 5212866077423626108151101 3845191511340132820650665 75857185255497 4102421159920834668122154 944173373361625090982343 rfl rfl rfl
    _ = (1524899942890708295651463 * 543911058923344425734067 ^ 37928592627748) % 5212866077423626108151101 := pm_odd 4102421159920834668122154 75857185255497 5212866077423626108151101 944173373361625090982343 37928592627748 543911058923344425734067 1524899942890708295651463 rfl rfl rfl
    _ = (1524899942890708295651463 * 942093731793657353139036 ^ 18964296313874) % 5212866077423626108151101 := pm_even 543911058923344425734067 37928592627748 5212866077423626108151101 1524899942890708295651463 18964296313874 942093731793657353139036 rfl rfl
    _ = (1524899942890708295651463 * 1723677103470890701378278 ^ 9482148156937) % 5212866077423626108151101 := pm_even 942093731793657353139036 18964296313874 5212866077423626108151101 1524899942890708295651463 9482148156937 1723677103470890701378278 rfl rfl
    _ = (1975317173449857397537258 * 1470212553374727395040404 ^ 4741074078468) % 5212866077423626108151101 := pm_odd 1723677103470890701378278 9482148156937 5212866077423626108151101 1524899942890708295651463 4741074078468 1470212553374727395040404 1975317173449857397537258 rfl rfl rfl
    _ = (1975317173449857397537258 * 4976660329693521109843473 ^ 2370537039234) % 5212866077423626108151101 := pm_even 1470212553374727395040404 4741074078468 5212866077423626108151101 1975317173449857397537258 2370537039234 4976660329693521109843473 rfl rfl
    _ = (1975317173449857397537258 * 1346755302647200649334357 ^ 1185268519617) % 5212866077423626108151101 := pm_even 4976660329693521109843473 2370537039234 5212866077423626108151101 1975317173449857397537258 1185268519617 1346755302647200649334357 rfl rfl
    _ = (1316568203988627580789542 * 32644398900788056482830 ^ 592634259808) % 5212866077423626108151101 := pm_odd 1346755302647200649334357 1185268519617 5212866077423626108151101 1975317173449857397537258 592634259808 32644398900788056482830 1316568203988627580789542 rfl rfl rfl
    _ = (1316568203988627580789542 * 4514667849357622024854188 ^ 296317129904) % 5212866077423626108151101 := pm_even 32644398900788056482830 592634259808 5212866077423626108151101 1316568203988627580789542 296317129904 4514667849357622024854188 rfl rfl
    _ = (1316568203988627580789542 * 4097908464721821561612135 ^ 148158564952) % 5212866077423626108151101 := pm_even 4514667849357622024854188 296317129904 5212866077423626108151101 1316568203988627580789542 148158564952 4097908464721821561612135 rfl rfl
    _ = (1316568203988627580789542 * 4732229861717732476486685 ^ 74079282476) % 5212866077423626108151101 := pm_even 4097908464721821561612135 148158564952 5212866077423626108151101 1316568203988627580789542 74079282476 4732229861717732476486685 rfl rfl
    _ = (1316568203988627580789542 * 45339660850302233000139 ^ 37039641238) % 5212866077423626108151101 := pm_even 4732229861717732476486685 74079282476 5212866077423626108151101 1316568203988627580789542 37039641238 45339660850302233000139 rfl rfl
    _ = (1316568203988627580789542 * 5156559697885165829650063 ^ 18519820619) % 5212866077423626108151101 := pm_even 45339660850302233000139 37039641238 5212866077423626108151101 1316568203988627580789542 18519820619 5156559697885165829650063 rfl rfl
    _ = (4121488158821069409689327 * 1949153351846604634108959 ^ 9259910309) % 5212866077423626108151101 := pm_odd 5156559697885165829650063 18519820619 5212866077423626108151101 1316568203988627580789542 9259910309 1949153351846604634108959 4121488158821069409689327 rfl rfl rfl
    _ = (4194798207318292501761643 * 657187693197678682753281 ^ 4629955154) % 5212866077423626108151101 := pm_odd 1949153351846604634108959 9259910309 5212866077423626108151101 4121488158821069409689327 4629955154 657187693197678682753281 4194798207318292501761643 rfl rfl rfl
    _ = (4194798207318292501761643 * 2660934583641495770411402 ^ 2314977577) % 5212866077423626108151101 := pm_even 657187693197678682753281 4629955154 5212866077423626108151101 4194798207318292501761643 2314977577 2660934583641495770411402 rfl rfl
    _ = (3647843165319673969251574 * 1823316128524932921913679 ^ 1157488788) % 5212866077423626108151101 := pm_odd 2660934583641495770411402 2314977577 5212866077423626108151101 4194798207318292501761643 1157488788 1823316128524932921913679 3647843165319673969251574 rfl rfl rfl
    _ = (3647843165319673969251574 * 1128570543868368589971464 ^ 578744394) % 5212866077423626108151101 := pm_even 1823316128524932921913679 1157488788 5212866077423626108151101 3647843165319673969251574 578744394 1128570543868368589971464 rfl rfl
    _ = (3647843165319673969251574 * 1382384292655946229153046 ^ 289372197) % 5212866077423626108151101 := pm_even 1128570543868368589971464 578744394 5212866077423626108151101 3647843165319673969251574 289372197 1382384292655946229153046 rfl rfl
    _ = (1611455768003819473312979 * 2921570168482844409728025 ^ 144686098) % 5212866077423626108151101 := pm_odd 1382384292655946229153046 289372197 5212866077423626108151101 3647843165319673969251574 144686098 2921570168482844409728025 1611455768003819473312979 rfl rfl rfl
    _ = (1611455768003819473312979 * 1350266089368027311947645 ^ 72343049) % 5212866077423626108151101 := pm_even 2921570168482844409728025 144686098 5212866077423626108151101 1611455768003819473312979 72343049 1350266089368027311947645 rfl rfl
    _ = (3072972462391142973298886 * 3766590189803355962337614 ^ 36171524) % 5212866077423626108151101 := pm_odd 1350266089368027311947645 72343049 5212866077423626108151101 1611455768003819473312979 36171524 3766590189803355962337614 3072972462391142973298886 rfl rfl rfl
    _ = (3072972462391142973298886 * 74824378352191731502604 ^ 18085762) % 5212866077423626108151101 := pm_even 3766590189803355962337614 36171524 5212866077423626108151101 3072972462391142973298886 18085762 74824378352191731502604 rfl rfl
    _ = (3072972462391142973298886 * 2898113771641634315688630 ^ 9042881) % 5212866077423626108151101 := pm_even 74824378352191731502604 18085762 5212866077423626108151101 3072972462391142973298886 9042881 2898113771641634315688630 rfl rfl
    _ = (2774438156851097692291462 * 2256962267221458136972149 ^ 4521440) % 5212866077423626108151101 := pm_odd 2898113771641634315688630 9042881 5212866077423626108151101 3072972462391142973298886 4521440 2256962267221458136972149 2774438156851097692291462 rfl rfl rfl
    _ = (2774438156851097692291462 * 1369332264547953311528304 ^ 2260720) % 5212866077423626108151101 := pm_even 2256962267221458136972149 4521440 5212866077423626108151101 2774438156851097692291462 2260720 1369332264547953311528304 rfl rfl
    _ = (2774438156851097692291462 * 2911157829134378096722844 ^ 1130360) % 5212866077423626108151101 := pm_even 1369332264547953311528304 2260720 5212866077423626108151101 2774438156851097692291462 1130360 2911157829134378096722844 rfl rfl
    _ = (2774438156851097692291462 * 1616164939037686962343478 ^ 565180) % 5212866077423626108151101 := pm_even 2911157829134378096722844 1130360 5212866077423626108151101 2774438156851097692291462 565180 1616164939037686962343478 rfl rfl
    _ = (2774438156851097692291462 * 4628308925594267874391599 ^ 282590) % 5212866077423626108151101 := pm_even 1616164939037686962343478 565180 5212866077423626108151101 2774438156851097692291462 282590 4628308925594267874391599 rfl rfl
    _ = (2774438156851097692291462 * 4040292300554899241331492 ^ 141295) % 5212866077423626108151101 := pm_even 4628308925594267874391599 282590 5212866077423626108151101 2774438156851097692291462 141295 4040292300554899241331492 rfl rfl
    _ = (3385780674445791261400939 * 370749027572898953187474 ^ 70647) % 5212866077423626108151101 := pm_odd 4040292300554899241331492 141295 5212866077423626108151101 2774438156851097692291462 70647 370749027572898953187474 3385780674445791261400939 rfl rfl rfl
    _ = (832581733330566683948723 * 2103610292832809670324038 ^ 35323) % 5212866077423626108151101 := pm_odd 370749027572898953187474 70647 5212866077423626108151101 3385780674445791261400939 35323 2103610292832809670324038 832581733330566683948723 rfl rfl rfl
    _ = (4929420233998714572147613 * 2586849148432339679252272 ^ 17661) % 5212866077423626108151101 := pm_odd 2103610292832809670324038 35323 5212866077423626108151101 832581733330566683948723 17661 2586849148432339679252272 4929420233998714572147613 rfl rfl rfl
    _ = (3767162690133044167702853 * 1314270101063983035681669 ^ 8830) % 5212866077423626108151101 := pm_odd 2586849148432339679252272 17661 5212866077423626108151101 4929420233998714572147613 8830 1314270101063983035681669 3767162690133044167702853 rfl rfl rfl
    _ = (3767162690133044167702853 * 1928135436231948398029928 ^ 4415) % 5212866077423626108151101 := pm_even 1314270101063983035681669 8830 5212866077423626108151101 3767162690133044167702853 4415 1928135436231948398029928 rfl rfl
    _ = (2961657442167580121603315 * 3789920802027671406018419 ^ 2207) % 5212866077423626108151101 := pm_odd 1928135436231948398029928 4415 5212866077423626108151101 3767162690133044167702853 2207 3789920802027671406018419 2961657442167580121603315 rfl rfl rfl
    _ = (2123777197472519380203598 * 1485520129454695334822647 ^ 1103) % 5212866077423626108151101 := pm_odd 3789920802027671406018419 2207 5212866077423626108151101 2961657442167580121603315 1103 1485520129454695334822647 2123777197472519380203598 rfl rfl rfl
    _ = (2361670079890388272587017 * 5132248878892110411518490 ^ 551) % 5212866077423626108151101 := pm_odd 1485520129454695334822647 1103 5212866077423626108151101 2123777197472519380203598 551 5132248878892110411518490 2361670079890388272587017 rfl rfl rfl
    _ = (4764108038834475474456282 * 4378651553898024519873617 ^ 275) % 5212866077423626108151101 := pm_odd 5132248878892110411518490 551 5212866077423626108151101 2361670079890388272587017 275 4378651553898024519873617 4764108038834475474456282 rfl rfl rfl
    _ = (2722570266408642146168754 * 3243883827739020941189187 ^ 137) % 5212866077423626108151101 := pm_odd 4378651553898024519873617 275 5212866077423626108151101 4764108038834475474456282 137 3243883827739020941189187 2722570266408642146168754 rfl rfl rfl
    _ = (4918508673687107253207583 * 2728479801830769744850777 ^ 68) % 5212866077423626108151101 := pm_odd 3243883827739020941189187 137 5212866077423626108151101 2722570266408642146168754 68 2728479801830769744850777 4918508673687107253207583 rfl rfl rfl
    _ = (4918508673687107253207583 * 1817576160313931486624995 ^ 34) % 5212866077423626108151101 := pm_even 2728479801830769744850777 68 5212866077423626108151101 4918508673687107253207583 34 1817576160313931486624995 rfl rfl
    _ = (4918508673687107253207583 * 2481163151053481532161019 ^ 17) % 5212866077423626108151101 := pm_even 1817576160313931486624995 34 5212866077423626108151101 4918508673687107253207583 17 2481163151053481532161019 rfl rfl
    _ = (2083657460753835719246236 * 3742704704576256744484093 ^ 8) % 5212866077423626108151101 := pm_odd 2481163151053481532161019 17 5212866077423626108151101 4918508673687107253207583 8 3742704704576256744484093 2083657460753835719246236 rfl rfl rfl
    _ = (2083657460753835719246236 * 1494597597421623235601102 ^ 4) % 5212866077423626108151101 := pm_even 3742704704576256744484093 8 5212866077423626108151101 2083657460753835719246236 4 1494597597421623235601102 rfl rfl
    _ = (2083657460753835719246236 * 3654019669527609987322529 ^ 2) % 5212866077423626108151101 := pm_even 1494597597421623235601102 4 5212866077423626108151101 2083657460753835719246236 2 3654019669527609987322529 rfl rfl
    _ = (2083657460753835719246236 * 3931156431415910420049460 ^ 1) % 5212866077423626108151101 := pm_even 3654019669527609987322529 2 5212866077423626108151101 2083657460753835719246236 1 3931156431415910420049460 rfl rfl
    _ = (1 * 4782920072620862635641898 ^ 0) % 5212866077423626108151101 := pm_odd 3931156431415910420049460 1 5212866077423626108151101 2083657460753835719246236 0 4782920072620862635641898 1 rfl rfl rfl
    _ = 1 := by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 1 < 5212866077423626108151101)]

private theorem pow_q7_sub : (2 : Nat) ^ 2444700 % 5212866077423626108151101 = 4299173421927702740126828 := by
  calc (2 : Nat) ^ 2444700 % 5212866077423626108151101
      = (1 * (2 : Nat) ^ 2444700) % 5212866077423626108151101 := pm_start 2 2444700 5212866077423626108151101
    _ = (1 * 4 ^ 1222350) % 5212866077423626108151101 := pm_even 2 2444700 5212866077423626108151101 1 1222350 4 rfl rfl
    _ = (1 * 16 ^ 611175) % 5212866077423626108151101 := pm_even 4 1222350 5212866077423626108151101 1 611175 16 rfl rfl
    _ = (16 * 256 ^ 305587) % 5212866077423626108151101 := pm_odd 16 611175 5212866077423626108151101 1 305587 256 16 rfl rfl rfl
    _ = (4096 * 65536 ^ 152793) % 5212866077423626108151101 := pm_odd 256 305587 5212866077423626108151101 16 152793 65536 4096 rfl rfl rfl
    _ = (268435456 * 4294967296 ^ 76396) % 5212866077423626108151101 := pm_odd 65536 152793 5212866077423626108151101 4096 76396 4294967296 268435456 rfl rfl rfl
    _ = (268435456 * 18446744073709551616 ^ 38198) % 5212866077423626108151101 := pm_even 4294967296 76396 5212866077423626108151101 268435456 38198 18446744073709551616 rfl rfl
    _ = (268435456 * 494927872 ^ 19099) % 5212866077423626108151101 := pm_even 18446744073709551616 38198 5212866077423626108151101 268435456 19099 494927872 rfl rfl
    _ = (132856189007429632 * 244953598482448384 ^ 9549) % 5212866077423626108151101 := pm_odd 494927872 19099 5212866077423626108151101 268435456 9549 244953598482448384 132856189007429632 rfl rfl rfl
    _ = (3807835767493039383735833 * 1970733183811153571491563 ^ 4774) % 5212866077423626108151101 := pm_odd 244953598482448384 9549 5212866077423626108151101 132856189007429632 4774 1970733183811153571491563 3807835767493039383735833 rfl rfl rfl
    _ = (3807835767493039383735833 * 3893702858155886513012704 ^ 2387) % 5212866077423626108151101 := pm_even 1970733183811153571491563 4774 5212866077423626108151101 3807835767493039383735833 2387 3893702858155886513012704 rfl rfl
    _ = (4733963855897904846871529 * 1543378603315001843868640 ^ 1193) % 5212866077423626108151101 := pm_odd 3893702858155886513012704 2387 5212866077423626108151101 3807835767493039383735833 1193 1543378603315001843868640 4733963855897904846871529 rfl rfl rfl
    _ = (385578883960819729089963 * 3563942007607846210700378 ^ 596) % 5212866077423626108151101 := pm_odd 1543378603315001843868640 1193 5212866077423626108151101 4733963855897904846871529 596 3563942007607846210700378 385578883960819729089963 rfl rfl rfl
    _ = (385578883960819729089963 * 908889716521239228811335 ^ 298) % 5212866077423626108151101 := pm_even 3563942007607846210700378 596 5212866077423626108151101 385578883960819729089963 298 908889716521239228811335 rfl rfl
    _ = (385578883960819729089963 * 1799757897234094925342399 ^ 149) % 5212866077423626108151101 := pm_even 908889716521239228811335 298 5212866077423626108151101 385578883960819729089963 149 1799757897234094925342399 rfl rfl
    _ = (1682125056852581419152862 * 4587618501430948379123 ^ 74) % 5212866077423626108151101 := pm_odd 1799757897234094925342399 149 5212866077423626108151101 385578883960819729089963 74 4587618501430948379123 1682125056852581419152862 rfl rfl rfl
    _ = (1682125056852581419152862 * 801660927252657099777704 ^ 37) % 5212866077423626108151101 := pm_even 4587618501430948379123 74 5212866077423626108151101 1682125056852581419152862 37 801660927252657099777704 rfl rfl
    _ = (3793849833250268206889130 * 3783740925355557440111175 ^ 18) % 5212866077423626108151101 := pm_odd 801660927252657099777704 37 5212866077423626108151101 1682125056852581419152862 18 3783740925355557440111175 3793849833250268206889130 rfl rfl rfl
    _ = (3793849833250268206889130 * 1390132620474247673038406 ^ 9) % 5212866077423626108151101 := pm_even 3783740925355557440111175 18 5212866077423626108151101 3793849833250268206889130 9 1390132620474247673038406 rfl rfl
    _ = (2623185702144994846317935 * 2628542028199664157993480 ^ 4) % 5212866077423626108151101 := pm_odd 1390132620474247673038406 9 5212866077423626108151101 3793849833250268206889130 4 2628542028199664157993480 2623185702144994846317935 rfl rfl rfl
    _ = (2623185702144994846317935 * 4619596315084563965781124 ^ 2) % 5212866077423626108151101 := pm_even 2628542028199664157993480 4 5212866077423626108151101 2623185702144994846317935 2 4619596315084563965781124 rfl rfl
    _ = (2623185702144994846317935 * 4750414033246752257026282 ^ 1) % 5212866077423626108151101 := pm_even 4619596315084563965781124 2 5212866077423626108151101 2623185702144994846317935 1 4750414033246752257026282 rfl rfl
    _ = (4299173421927702740126828 * 3672316753927052751287165 ^ 0) % 5212866077423626108151101 := pm_odd 4750414033246752257026282 1 5212866077423626108151101 2623185702144994846317935 0 3672316753927052751287165 4299173421927702740126828 rfl rfl rfl
    _ = 4299173421927702740126828 := by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 4299173421927702740126828 < 5212866077423626108151101)]

private theorem prime_5212866077423626108151101 : IsPrime 5212866077423626108151101 :=
  pillar_v_pock_pocklington_one 5212866077423626108151101 5212866077423626108151100 2132313198929777113 2444700 2 4299173421927702740126828 2496881017124349763912310 2059236578707998782274469
    (by decide) rfl rfl (by decide) prime_2132313198929777113 pow_q7_full pow_q7_sub rfl

private theorem pow_p106_full : (2 : Nat) ^ 81129638414606681695789005143946 % 81129638414606681695789005143947 = 1 := by
  calc (2 : Nat) ^ 81129638414606681695789005143946 % 81129638414606681695789005143947
      = (1 * (2 : Nat) ^ 81129638414606681695789005143946) % 81129638414606681695789005143947 := pm_start 2 81129638414606681695789005143946 81129638414606681695789005143947
    _ = (1 * 4 ^ 40564819207303340847894502571973) % 81129638414606681695789005143947 := pm_even 2 81129638414606681695789005143946 81129638414606681695789005143947 1 40564819207303340847894502571973 4 rfl rfl
    _ = (4 * 16 ^ 20282409603651670423947251285986) % 81129638414606681695789005143947 := pm_odd 4 40564819207303340847894502571973 81129638414606681695789005143947 1 20282409603651670423947251285986 16 4 rfl rfl rfl
    _ = (4 * 256 ^ 10141204801825835211973625642993) % 81129638414606681695789005143947 := pm_even 16 20282409603651670423947251285986 81129638414606681695789005143947 4 10141204801825835211973625642993 256 rfl rfl
    _ = (1024 * 65536 ^ 5070602400912917605986812821496) % 81129638414606681695789005143947 := pm_odd 256 10141204801825835211973625642993 81129638414606681695789005143947 4 5070602400912917605986812821496 65536 1024 rfl rfl rfl
    _ = (1024 * 4294967296 ^ 2535301200456458802993406410748) % 81129638414606681695789005143947 := pm_even 65536 5070602400912917605986812821496 81129638414606681695789005143947 1024 2535301200456458802993406410748 4294967296 rfl rfl
    _ = (1024 * 18446744073709551616 ^ 1267650600228229401496703205374) % 81129638414606681695789005143947 := pm_even 4294967296 2535301200456458802993406410748 81129638414606681695789005143947 1024 1267650600228229401496703205374 18446744073709551616 rfl rfl
    _ = (1024 * 490733568 ^ 633825300114114700748351602687) % 81129638414606681695789005143947 := pm_even 18446744073709551616 1267650600228229401496703205374 81129638414606681695789005143947 1024 633825300114114700748351602687 490733568 rfl rfl
    _ = (502511173632 * 240819434762010624 ^ 316912650057057350374175801343) % 81129638414606681695789005143947 := pm_odd 490733568 633825300114114700748351602687 81129638414606681695789005143947 1024 316912650057057350374175801343 240819434762010624 502511173632 rfl rfl rfl
    _ = (121014456795652817274292666368 * 67438331065120197200473416091218 ^ 158456325028528675187087900671) % 81129638414606681695789005143947 := pm_odd 240819434762010624 316912650057057350374175801343 81129638414606681695789005143947 502511173632 158456325028528675187087900671 67438331065120197200473416091218 121014456795652817274292666368 rfl rfl rfl
    _ = (60999821823281339572092579887276 * 29650271610343777897966046349257 ^ 79228162514264337593543950335) % 81129638414606681695789005143947 := pm_odd 67438331065120197200473416091218 158456325028528675187087900671 81129638414606681695789005143947 121014456795652817274292666368 79228162514264337593543950335 29650271610343777897966046349257 60999821823281339572092579887276 rfl rfl rfl
    _ = (33110298086922795719514763677112 * 17432386581218828694022446295830 ^ 39614081257132168796771975167) % 81129638414606681695789005143947 := pm_odd 29650271610343777897966046349257 79228162514264337593543950335 81129638414606681695789005143947 60999821823281339572092579887276 39614081257132168796771975167 17432386581218828694022446295830 33110298086922795719514763677112 rfl rfl rfl
    _ = (49756352908604433284143451333625 * 24490659269954417287967658313230 ^ 19807040628566084398385987583) % 81129638414606681695789005143947 := pm_odd 17432386581218828694022446295830 39614081257132168796771975167 81129638414606681695789005143947 33110298086922795719514763677112 19807040628566084398385987583 24490659269954417287967658313230 49756352908604433284143451333625 rfl rfl rfl
    _ = (77047083867031881110495426847565 * 31579063287901684235533919687228 ^ 9903520314283042199192993791) % 81129638414606681695789005143947 := pm_odd 24490659269954417287967658313230 19807040628566084398385987583 81129638414606681695789005143947 49756352908604433284143451333625 9903520314283042199192993791 31579063287901684235533919687228 77047083867031881110495426847565 rfl rfl rfl
    _ = (40558520141678011364484038926270 * 64212441997154910676668337690274 ^ 4951760157141521099596496895) % 81129638414606681695789005143947 := pm_odd 31579063287901684235533919687228 9903520314283042199192993791 81129638414606681695789005143947 77047083867031881110495426847565 4951760157141521099596496895 64212441997154910676668337690274 40558520141678011364484038926270 rfl rfl rfl
    _ = (13913441763579360940784332824350 * 46060500799560523842211318471058 ^ 2475880078570760549798248447) % 81129638414606681695789005143947 := pm_odd 64212441997154910676668337690274 4951760157141521099596496895 81129638414606681695789005143947 40558520141678011364484038926270 2475880078570760549798248447 46060500799560523842211318471058 13913441763579360940784332824350 rfl rfl rfl
    _ = (57081282307993515595907499396324 * 47861664096745235197574273381602 ^ 1237940039285380274899124223) % 81129638414606681695789005143947 := pm_odd 46060500799560523842211318471058 2475880078570760549798248447 81129638414606681695789005143947 13913441763579360940784332824350 1237940039285380274899124223 47861664096745235197574273381602 57081282307993515595907499396324 rfl rfl rfl
    _ = (27807645365789554523095391461151 * 40227593180864543444444770725759 ^ 618970019642690137449562111) % 81129638414606681695789005143947 := pm_odd 47861664096745235197574273381602 1237940039285380274899124223 81129638414606681695789005143947 57081282307993515595907499396324 618970019642690137449562111 40227593180864543444444770725759 27807645365789554523095391461151 rfl rfl rfl
    _ = (63799619654025803993143560444951 * 60404194176215322042913591459371 ^ 309485009821345068724781055) % 81129638414606681695789005143947 := pm_odd 40227593180864543444444770725759 618970019642690137449562111 81129638414606681695789005143947 27807645365789554523095391461151 309485009821345068724781055 60404194176215322042913591459371 63799619654025803993143560444951 rfl rfl rfl
    _ = (59107293545648152686370370839665 * 17766561791020836697568245818018 ^ 154742504910672534362390527) % 81129638414606681695789005143947 := pm_odd 60404194176215322042913591459371 309485009821345068724781055 81129638414606681695789005143947 63799619654025803993143560444951 154742504910672534362390527 17766561791020836697568245818018 59107293545648152686370370839665 rfl rfl rfl
    _ = (8099509429315300954241358134195 * 58812159602834531361168264681919 ^ 77371252455336267181195263) % 81129638414606681695789005143947 := pm_odd 17766561791020836697568245818018 154742504910672534362390527 81129638414606681695789005143947 59107293545648152686370370839665 77371252455336267181195263 58812159602834531361168264681919 8099509429315300954241358134195 rfl rfl rfl
    _ = (6725211718837135234614704382251 * 61776421507562389655781171616657 ^ 38685626227668133590597631) % 81129638414606681695789005143947 := pm_odd 58812159602834531361168264681919 77371252455336267181195263 81129638414606681695789005143947 8099509429315300954241358134195 38685626227668133590597631 61776421507562389655781171616657 6725211718837135234614704382251 rfl rfl rfl
    _ = (18214359957443781822120640019703 * 4094821336353165187916474762472 ^ 19342813113834066795298815) % 81129638414606681695789005143947 := pm_odd 61776421507562389655781171616657 38685626227668133590597631 81129638414606681695789005143947 6725211718837135234614704382251 19342813113834066795298815 4094821336353165187916474762472 18214359957443781822120640019703 rfl rfl rfl
    _ = (44088776283353530511751154030578 * 79573869646413491502649738694939 ^ 9671406556917033397649407) % 81129638414606681695789005143947 := pm_odd 4094821336353165187916474762472 19342813113834066795298815 81129638414606681695789005143947 18214359957443781822120640019703 9671406556917033397649407 79573869646413491502649738694939 44088776283353530511751154030578 rfl rfl rfl
    _ = (10455591424464570934318282662460 * 6391404481989781594490200720053 ^ 4835703278458516698824703) % 81129638414606681695789005143947 := pm_odd 79573869646413491502649738694939 9671406556917033397649407 81129638414606681695789005143947 44088776283353530511751154030578 4835703278458516698824703 6391404481989781594490200720053 10455591424464570934318282662460 rfl rfl rfl
    _ = (75600693521456327753765442994117 * 46671586823803840633171813978460 ^ 2417851639229258349412351) % 81129638414606681695789005143947 := pm_odd 6391404481989781594490200720053 4835703278458516698824703 81129638414606681695789005143947 10455591424464570934318282662460 2417851639229258349412351 46671586823803840633171813978460 75600693521456327753765442994117 rfl rfl rfl
    _ = (28777109180560016937598667163961 * 8871272806642298894633920383210 ^ 1208925819614629174706175) % 81129638414606681695789005143947 := pm_odd 46671586823803840633171813978460 2417851639229258349412351 81129638414606681695789005143947 75600693521456327753765442994117 1208925819614629174706175 8871272806642298894633920383210 28777109180560016937598667163961 rfl rfl rfl
    _ = (69045146012977119787019437303617 * 1516332130546827049018933342141 ^ 604462909807314587353087) % 81129638414606681695789005143947 := pm_odd 8871272806642298894633920383210 1208925819614629174706175 81129638414606681695789005143947 28777109180560016937598667163961 604462909807314587353087 1516332130546827049018933342141 69045146012977119787019437303617 rfl rfl rfl
    _ = (11411141727137708769069742040926 * 40994843095069114172726029301297 ^ 302231454903657293676543) % 81129638414606681695789005143947 := pm_odd 1516332130546827049018933342141 604462909807314587353087 81129638414606681695789005143947 69045146012977119787019437303617 302231454903657293676543 40994843095069114172726029301297 11411141727137708769069742040926 rfl rfl rfl
    _ = (77818676616010294543394082004200 * 14623447933672789717556498081122 ^ 151115727451828646838271) % 81129638414606681695789005143947 := pm_odd 40994843095069114172726029301297 302231454903657293676543 81129638414606681695789005143947 11411141727137708769069742040926 151115727451828646838271 14623447933672789717556498081122 77818676616010294543394082004200 rfl rfl rfl
    _ = (24922135074803721218789706640926 * 66046600428887959146089683235174 ^ 75557863725914323419135) % 81129638414606681695789005143947 := pm_odd 14623447933672789717556498081122 151115727451828646838271 81129638414606681695789005143947 77818676616010294543394082004200 75557863725914323419135 66046600428887959146089683235174 24922135074803721218789706640926 rfl rfl rfl
    _ = (49539602537442322425548361530471 * 77843595620402683351606702611609 ^ 37778931862957161709567) % 81129638414606681695789005143947 := pm_odd 66046600428887959146089683235174 75557863725914323419135 81129638414606681695789005143947 24922135074803721218789706640926 37778931862957161709567 77843595620402683351606702611609 49539602537442322425548361530471 rfl rfl rfl
    _ = (4442743643455816191028741644034 * 19820826094557116495053561100767 ^ 18889465931478580854783) % 81129638414606681695789005143947 := pm_odd 77843595620402683351606702611609 37778931862957161709567 81129638414606681695789005143947 49539602537442322425548361530471 18889465931478580854783 19820826094557116495053561100767 4442743643455816191028741644034 rfl rfl rfl
    _ = (25458066965619672115523071556172 * 45323279293913853602034460670044 ^ 9444732965739290427391) % 81129638414606681695789005143947 := pm_odd 19820826094557116495053561100767 18889465931478580854783 81129638414606681695789005143947 4442743643455816191028741644034 9444732965739290427391 45323279293913853602034460670044 25458066965619672115523071556172 rfl rfl rfl
    _ = (49986086065050823388358910535527 * 27051360765109779485231923876415 ^ 4722366482869645213695) % 81129638414606681695789005143947 := pm_odd 45323279293913853602034460670044 9444732965739290427391 81129638414606681695789005143947 25458066965619672115523071556172 4722366482869645213695 27051360765109779485231923876415 49986086065050823388358910535527 rfl rfl rfl
    _ = (74800367183950873426974087255984 * 4480997255700279752806032462073 ^ 2361183241434822606847) % 81129638414606681695789005143947 := pm_odd 27051360765109779485231923876415 4722366482869645213695 81129638414606681695789005143947 49986086065050823388358910535527 2361183241434822606847 4480997255700279752806032462073 74800367183950873426974087255984 rfl rfl rfl
    _ = (35385755008649018627149881075444 * 25733968554066627386585343945227 ^ 1180591620717411303423) % 81129638414606681695789005143947 := pm_odd 4480997255700279752806032462073 2361183241434822606847 81129638414606681695789005143947 74800367183950873426974087255984 1180591620717411303423 25733968554066627386585343945227 35385755008649018627149881075444 rfl rfl rfl
    _ = (48701177045830193995320865944573 * 31487828489158566115595554366817 ^ 590295810358705651711) % 81129638414606681695789005143947 := pm_odd 25733968554066627386585343945227 1180591620717411303423 81129638414606681695789005143947 35385755008649018627149881075444 590295810358705651711 31487828489158566115595554366817 48701177045830193995320865944573 rfl rfl rfl
    _ = (59866662440605021033483994402868 * 65212540249985155039927616115819 ^ 295147905179352825855) % 81129638414606681695789005143947 := pm_odd 31487828489158566115595554366817 590295810358705651711 81129638414606681695789005143947 48701177045830193995320865944573 295147905179352825855 65212540249985155039927616115819 59866662440605021033483994402868 rfl rfl rfl
    _ = (40158736235003565773330198730222 * 22047575475620854597364650074005 ^ 147573952589676412927) % 81129638414606681695789005143947 := pm_odd 65212540249985155039927616115819 295147905179352825855 81129638414606681695789005143947 59866662440605021033483994402868 147573952589676412927 22047575475620854597364650074005 40158736235003565773330198730222 rfl rfl rfl
    _ = (80803570659801609662650286706251 * 74710954202795042651098578456397 ^ 73786976294838206463) % 81129638414606681695789005143947 := pm_odd 22047575475620854597364650074005 147573952589676412927 81129638414606681695789005143947 40158736235003565773330198730222 73786976294838206463 74710954202795042651098578456397 80803570659801609662650286706251 rfl rfl rfl
    _ = (49625772857814781245898273431779 * 78432615319787094123983371978042 ^ 36893488147419103231) % 81129638414606681695789005143947 := pm_odd 74710954202795042651098578456397 73786976294838206463 81129638414606681695789005143947 80803570659801609662650286706251 36893488147419103231 78432615319787094123983371978042 49625772857814781245898273431779 rfl rfl rfl
    _ = (22437737254250595630159610408126 * 40553995466459754471462333447799 ^ 18446744073709551615) % 81129638414606681695789005143947 := pm_odd 78432615319787094123983371978042 36893488147419103231 81129638414606681695789005143947 49625772857814781245898273431779 18446744073709551615 40553995466459754471462333447799 22437737254250595630159610408126 rfl rfl rfl
    _ = (37476343809097224163668758427801 * 32881202970590043102792146093548 ^ 9223372036854775807) % 81129638414606681695789005143947 := pm_odd 40553995466459754471462333447799 18446744073709551615 81129638414606681695789005143947 22437737254250595630159610408126 9223372036854775807 32881202970590043102792146093548 37476343809097224163668758427801 rfl rfl rfl
    _ = (16529663257481081270388237891774 * 45687406977138593857559095652488 ^ 4611686018427387903) % 81129638414606681695789005143947 := pm_odd 32881202970590043102792146093548 9223372036854775807 81129638414606681695789005143947 37476343809097224163668758427801 4611686018427387903 45687406977138593857559095652488 16529663257481081270388237891774 rfl rfl rfl
    _ = (27011573906025067002992079430683 * 8869612806598642893915972323977 ^ 2305843009213693951) % 81129638414606681695789005143947 := pm_odd 45687406977138593857559095652488 4611686018427387903 81129638414606681695789005143947 16529663257481081270388237891774 2305843009213693951 8869612806598642893915972323977 27011573906025067002992079430683 rfl rfl rfl
    _ = (10018737297520032087296053854178 * 47511188696594502269156226647836 ^ 1152921504606846975) % 81129638414606681695789005143947 := pm_odd 8869612806598642893915972323977 2305843009213693951 81129638414606681695789005143947 27011573906025067002992079430683 1152921504606846975 47511188696594502269156226647836 10018737297520032087296053854178 rfl rfl rfl
    _ = (20541874859539563251288392027253 * 53447458489219074400803837980716 ^ 576460752303423487) % 81129638414606681695789005143947 := pm_odd 47511188696594502269156226647836 1152921504606846975 81129638414606681695789005143947 10018737297520032087296053854178 576460752303423487 53447458489219074400803837980716 20541874859539563251288392027253 rfl rfl rfl
    _ = (72869833051901286989568725417390 * 33144307042890767884256060953853 ^ 288230376151711743) % 81129638414606681695789005143947 := pm_odd 53447458489219074400803837980716 576460752303423487 81129638414606681695789005143947 20541874859539563251288392027253 288230376151711743 33144307042890767884256060953853 72869833051901286989568725417390 rfl rfl rfl
    _ = (80388768309619125573745766033237 * 55765187336950303442910011281299 ^ 144115188075855871) % 81129638414606681695789005143947 := pm_odd 33144307042890767884256060953853 288230376151711743 81129638414606681695789005143947 72869833051901286989568725417390 144115188075855871 55765187336950303442910011281299 80388768309619125573745766033237 rfl rfl rfl
    _ = (5668300273364954425674830506672 * 48323207372922786592903143802450 ^ 72057594037927935) % 81129638414606681695789005143947 := pm_odd 55765187336950303442910011281299 144115188075855871 81129638414606681695789005143947 80388768309619125573745766033237 72057594037927935 48323207372922786592903143802450 5668300273364954425674830506672 rfl rfl rfl
    _ = (27807059343356410096677436172574 * 2775805744014827402262930824736 ^ 36028797018963967) % 81129638414606681695789005143947 := pm_odd 48323207372922786592903143802450 72057594037927935 81129638414606681695789005143947 5668300273364954425674830506672 36028797018963967 2775805744014827402262930824736 27807059343356410096677436172574 rfl rfl rfl
    _ = (13390082519772158426984096941528 * 7275712135538552011383621858531 ^ 18014398509481983) % 81129638414606681695789005143947 := pm_odd 2775805744014827402262930824736 36028797018963967 81129638414606681695789005143947 27807059343356410096677436172574 18014398509481983 7275712135538552011383621858531 13390082519772158426984096941528 rfl rfl rfl
    _ = (13330648627252128859299145287273 * 1155615503674046438573255451768 ^ 9007199254740991) % 81129638414606681695789005143947 := pm_odd 7275712135538552011383621858531 18014398509481983 81129638414606681695789005143947 13390082519772158426984096941528 9007199254740991 1155615503674046438573255451768 13330648627252128859299145287273 rfl rfl rfl
    _ = (78957841466176042975846683602230 * 17536030677264439878509911574719 ^ 4503599627370495) % 81129638414606681695789005143947 := pm_odd 1155615503674046438573255451768 9007199254740991 81129638414606681695789005143947 13330648627252128859299145287273 4503599627370495 17536030677264439878509911574719 78957841466176042975846683602230 rfl rfl rfl
    _ = (72029682723491744524160727116810 * 52617574373997241679247006808254 ^ 2251799813685247) % 81129638414606681695789005143947 := pm_odd 17536030677264439878509911574719 4503599627370495 81129638414606681695789005143947 78957841466176042975846683602230 2251799813685247 52617574373997241679247006808254 72029682723491744524160727116810 rfl rfl rfl
    _ = (30083062361112783152718651684005 * 29395165193958501958669749702260 ^ 1125899906842623) % 81129638414606681695789005143947 := pm_odd 52617574373997241679247006808254 2251799813685247 81129638414606681695789005143947 72029682723491744524160727116810 1125899906842623 29395165193958501958669749702260 30083062361112783152718651684005 rfl rfl rfl
    _ = (11020746065056038047746875375154 * 35847096454853983662133919995975 ^ 562949953421311) % 81129638414606681695789005143947 := pm_odd 29395165193958501958669749702260 1125899906842623 81129638414606681695789005143947 30083062361112783152718651684005 562949953421311 35847096454853983662133919995975 11020746065056038047746875375154 rfl rfl rfl
    _ = (35364039219030235816304926194857 * 3426395035197877598160668901259 ^ 281474976710655) % 81129638414606681695789005143947 := pm_odd 35847096454853983662133919995975 562949953421311 81129638414606681695789005143947 11020746065056038047746875375154 281474976710655 3426395035197877598160668901259 35364039219030235816304926194857 rfl rfl rfl
    _ = (66472837230074883273793563688184 * 33689394274466488301087624429350 ^ 140737488355327) % 81129638414606681695789005143947 := pm_odd 3426395035197877598160668901259 281474976710655 81129638414606681695789005143947 35364039219030235816304926194857 140737488355327 33689394274466488301087624429350 66472837230074883273793563688184 rfl rfl rfl
    _ = (65809514251897091174462785122916 * 14015224603782025914736387899520 ^ 70368744177663) % 81129638414606681695789005143947 := pm_odd 33689394274466488301087624429350 140737488355327 81129638414606681695789005143947 66472837230074883273793563688184 70368744177663 14015224603782025914736387899520 65809514251897091174462785122916 rfl rfl rfl
    _ = (44300568398160625125254752628531 * 2825337792413826931378592685391 ^ 35184372088831) % 81129638414606681695789005143947 := pm_odd 14015224603782025914736387899520 70368744177663 81129638414606681695789005143947 65809514251897091174462785122916 35184372088831 2825337792413826931378592685391 44300568398160625125254752628531 rfl rfl rfl
    _ = (55370603349383442218812812747356 * 50759151074579119304599094733461 ^ 17592186044415) % 81129638414606681695789005143947 := pm_odd 2825337792413826931378592685391 35184372088831 81129638414606681695789005143947 44300568398160625125254752628531 17592186044415 50759151074579119304599094733461 55370603349383442218812812747356 rfl rfl rfl
    _ = (57647393709097897271487920663391 * 49049779707040796235585731075378 ^ 8796093022207) % 81129638414606681695789005143947 := pm_odd 50759151074579119304599094733461 17592186044415 81129638414606681695789005143947 55370603349383442218812812747356 8796093022207 49049779707040796235585731075378 57647393709097897271487920663391 rfl rfl rfl
    _ = (58692010577958038895020587233975 * 11882420752598580328500941889929 ^ 4398046511103) % 81129638414606681695789005143947 := pm_odd 49049779707040796235585731075378 8796093022207 81129638414606681695789005143947 57647393709097897271487920663391 4398046511103 11882420752598580328500941889929 58692010577958038895020587233975 rfl rfl rfl
    _ = (40686069032924892525276883406935 * 17975327409069361128204617203516 ^ 2199023255551) % 81129638414606681695789005143947 := pm_odd 11882420752598580328500941889929 4398046511103 81129638414606681695789005143947 58692010577958038895020587233975 2199023255551 17975327409069361128204617203516 40686069032924892525276883406935 rfl rfl rfl
    _ = (38957031160178592294472902431497 * 65824262246763993263692336374558 ^ 1099511627775) % 81129638414606681695789005143947 := pm_odd 17975327409069361128204617203516 2199023255551 81129638414606681695789005143947 40686069032924892525276883406935 1099511627775 65824262246763993263692336374558 38957031160178592294472902431497 rfl rfl rfl
    _ = (5762096279496010783182228265262 * 52551135879221448111036938658692 ^ 549755813887) % 81129638414606681695789005143947 := pm_odd 65824262246763993263692336374558 1099511627775 81129638414606681695789005143947 38957031160178592294472902431497 549755813887 52551135879221448111036938658692 5762096279496010783182228265262 rfl rfl rfl
    _ = (42935084884640467073713714330444 * 11093638717525029050628414932709 ^ 274877906943) % 81129638414606681695789005143947 := pm_odd 52551135879221448111036938658692 549755813887 81129638414606681695789005143947 5762096279496010783182228265262 274877906943 11093638717525029050628414932709 42935084884640467073713714330444 rfl rfl rfl
    _ = (21386166153086558589735373268255 * 71345873959367492124749272987491 ^ 137438953471) % 81129638414606681695789005143947 := pm_odd 11093638717525029050628414932709 274877906943 81129638414606681695789005143947 42935084884640467073713714330444 137438953471 71345873959367492124749272987491 21386166153086558589735373268255 rfl rfl rfl
    _ = (64991123474755143126398025642772 * 76768047937041054883761070513857 ^ 68719476735) % 81129638414606681695789005143947 := pm_odd 71345873959367492124749272987491 137438953471 81129638414606681695789005143947 21386166153086558589735373268255 68719476735 76768047937041054883761070513857 64991123474755143126398025642772 rfl rfl rfl
    _ = (38449166508982854488494329189196 * 69746984230988845907095713822726 ^ 34359738367) % 81129638414606681695789005143947 := pm_odd 76768047937041054883761070513857 68719476735 81129638414606681695789005143947 64991123474755143126398025642772 34359738367 69746984230988845907095713822726 38449166508982854488494329189196 rfl rfl rfl
    _ = (57806196456786087095848004792783 * 52807326912559273317336402840036 ^ 17179869183) % 81129638414606681695789005143947 := pm_odd 69746984230988845907095713822726 34359738367 81129638414606681695789005143947 38449166508982854488494329189196 17179869183 52807326912559273317336402840036 57806196456786087095848004792783 rfl rfl rfl
    _ = (68735618546071902569152375395534 * 52157972525109895779297007188948 ^ 8589934591) % 81129638414606681695789005143947 := pm_odd 52807326912559273317336402840036 17179869183 81129638414606681695789005143947 57806196456786087095848004792783 8589934591 52157972525109895779297007188948 68735618546071902569152375395534 rfl rfl rfl
    _ = (17061369017505617545521357742469 * 27907934776119591979586226781201 ^ 4294967295) % 81129638414606681695789005143947 := pm_odd 52157972525109895779297007188948 8589934591 81129638414606681695789005143947 68735618546071902569152375395534 4294967295 27907934776119591979586226781201 17061369017505617545521357742469 rfl rfl rfl
    _ = (32472481931469879622967371854475 * 51998122807308677827315882713342 ^ 2147483647) % 81129638414606681695789005143947 := pm_odd 27907934776119591979586226781201 4294967295 81129638414606681695789005143947 17061369017505617545521357742469 2147483647 51998122807308677827315882713342 32472481931469879622967371854475 rfl rfl rfl
    _ = (32256015600506857346047792438214 * 79212935018162754017570648230003 ^ 1073741823) % 81129638414606681695789005143947 := pm_odd 51998122807308677827315882713342 2147483647 81129638414606681695789005143947 32472481931469879622967371854475 1073741823 79212935018162754017570648230003 32256015600506857346047792438214 rfl rfl rfl
    _ = (58694938890258894680751562588394 * 36019528268004898926868903369038 ^ 536870911) % 81129638414606681695789005143947 := pm_odd 79212935018162754017570648230003 1073741823 81129638414606681695789005143947 32256015600506857346047792438214 536870911 36019528268004898926868903369038 58694938890258894680751562588394 rfl rfl rfl
    _ = (9977335670719634991264503027057 * 2158547052723710649507498919832 ^ 268435455) % 81129638414606681695789005143947 := pm_odd 36019528268004898926868903369038 536870911 81129638414606681695789005143947 58694938890258894680751562588394 268435455 2158547052723710649507498919832 9977335670719634991264503027057 rfl rfl rfl
    _ = (3529035774720867828839498280871 * 79559638554651401688627912795857 ^ 134217727) % 81129638414606681695789005143947 := pm_odd 2158547052723710649507498919832 268435455 81129638414606681695789005143947 9977335670719634991264503027057 134217727 79559638554651401688627912795857 3529035774720867828839498280871 rfl rfl rfl
    _ = (67950149395370688855213744404806 * 71728187456062406002273926542132 ^ 67108863) % 81129638414606681695789005143947 := pm_odd 79559638554651401688627912795857 134217727 81129638414606681695789005143947 3529035774720867828839498280871 67108863 71728187456062406002273926542132 67950149395370688855213744404806 rfl rfl rfl
    _ = (49904798987003867062553013625666 * 13908813177343064852366486464223 ^ 33554431) % 81129638414606681695789005143947 := pm_odd 71728187456062406002273926542132 67108863 81129638414606681695789005143947 67950149395370688855213744404806 33554431 13908813177343064852366486464223 49904798987003867062553013625666 rfl rfl rfl
    _ = (37559163462411221032020387333574 * 50316115201269907749792402109801 ^ 16777215) % 81129638414606681695789005143947 := pm_odd 13908813177343064852366486464223 33554431 81129638414606681695789005143947 49904798987003867062553013625666 16777215 50316115201269907749792402109801 37559163462411221032020387333574 rfl rfl rfl
    _ = (40741981897081358334992083768919 * 40428366020287322952732794017294 ^ 8388607) % 81129638414606681695789005143947 := pm_odd 50316115201269907749792402109801 16777215 81129638414606681695789005143947 37559163462411221032020387333574 8388607 40428366020287322952732794017294 40741981897081358334992083768919 rfl rfl rfl
    _ = (41661607902124930605528009282194 * 58442146918018704899512429901990 ^ 4194303) % 81129638414606681695789005143947 := pm_odd 40428366020287322952732794017294 8388607 81129638414606681695789005143947 40741981897081358334992083768919 4194303 58442146918018704899512429901990 41661607902124930605528009282194 rfl rfl rfl
    _ = (22850548382147991266465870330092 * 78797985180075358459422716115125 ^ 2097151) % 81129638414606681695789005143947 := pm_odd 58442146918018704899512429901990 4194303 81129638414606681695789005143947 41661607902124930605528009282194 2097151 78797985180075358459422716115125 22850548382147991266465870330092 rfl rfl rfl
    _ = (54038227736296399382514974034083 * 23983663099451540478227338350015 ^ 1048575) % 81129638414606681695789005143947 := pm_odd 78797985180075358459422716115125 2097151 81129638414606681695789005143947 22850548382147991266465870330092 1048575 23983663099451540478227338350015 54038227736296399382514974034083 rfl rfl rfl
    _ = (9708572615862264276108912857981 * 36168044040651678118659760878036 ^ 524287) % 81129638414606681695789005143947 := pm_odd 23983663099451540478227338350015 1048575 81129638414606681695789005143947 54038227736296399382514974034083 524287 36168044040651678118659760878036 9708572615862264276108912857981 rfl rfl rfl
    _ = (53031501412611743117205276835002 * 46473762720196248438632819417032 ^ 262143) % 81129638414606681695789005143947 := pm_odd 36168044040651678118659760878036 524287 81129638414606681695789005143947 9708572615862264276108912857981 262143 46473762720196248438632819417032 53031501412611743117205276835002 rfl rfl rfl
    _ = (27732675423411215833511548557374 * 52661984995617648034771586635016 ^ 131071) % 81129638414606681695789005143947 := pm_odd 46473762720196248438632819417032 262143 81129638414606681695789005143947 53031501412611743117205276835002 131071 52661984995617648034771586635016 27732675423411215833511548557374 rfl rfl rfl
    _ = (62445571025030321372277974022289 * 31819663437328162306664227591893 ^ 65535) % 81129638414606681695789005143947 := pm_odd 52661984995617648034771586635016 131071 81129638414606681695789005143947 27732675423411215833511548557374 65535 31819663437328162306664227591893 62445571025030321372277974022289 rfl rfl rfl
    _ = (25630584472508174095854408105754 * 50131596000286243740115548269075 ^ 32767) % 81129638414606681695789005143947 := pm_odd 31819663437328162306664227591893 65535 81129638414606681695789005143947 62445571025030321372277974022289 32767 50131596000286243740115548269075 25630584472508174095854408105754 rfl rfl rfl
    _ = (27367777620885113647590556728437 * 16329068284013939171321506704417 ^ 16383) % 81129638414606681695789005143947 := pm_odd 50131596000286243740115548269075 32767 81129638414606681695789005143947 25630584472508174095854408105754 16383 16329068284013939171321506704417 27367777620885113647590556728437 rfl rfl rfl
    _ = (33698575088059248056212249728449 * 13102704447326156036864925413189 ^ 8191) % 81129638414606681695789005143947 := pm_odd 16329068284013939171321506704417 16383 81129638414606681695789005143947 27367777620885113647590556728437 8191 13102704447326156036864925413189 33698575088059248056212249728449 rfl rfl rfl
    _ = (55016212556128030014870320800041 * 19683719468662588822685965352452 ^ 4095) % 81129638414606681695789005143947 := pm_odd 13102704447326156036864925413189 8191 81129638414606681695789005143947 33698575088059248056212249728449 4095 19683719468662588822685965352452 55016212556128030014870320800041 rfl rfl rfl
    _ = (22928526470787265152127133238715 * 47630050822897869919037569973094 ^ 2047) % 81129638414606681695789005143947 := pm_odd 19683719468662588822685965352452 4095 81129638414606681695789005143947 55016212556128030014870320800041 2047 47630050822897869919037569973094 22928526470787265152127133238715 rfl rfl rfl
    _ = (55078881012894831435634953370374 * 34447379331968837257150007916318 ^ 1023) % 81129638414606681695789005143947 := pm_odd 47630050822897869919037569973094 2047 81129638414606681695789005143947 22928526470787265152127133238715 1023 34447379331968837257150007916318 55078881012894831435634953370374 rfl rfl rfl
    _ = (36748294918891773472783183586236 * 67130273255382522215500797331515 ^ 511) % 81129638414606681695789005143947 := pm_odd 34447379331968837257150007916318 1023 81129638414606681695789005143947 55078881012894831435634953370374 511 67130273255382522215500797331515 36748294918891773472783183586236 rfl rfl rfl
    _ = (45724339271545434417477054251858 * 19129464899147495623896882335985 ^ 255) % 81129638414606681695789005143947 := pm_odd 67130273255382522215500797331515 511 81129638414606681695789005143947 36748294918891773472783183586236 255 19129464899147495623896882335985 45724339271545434417477054251858 rfl rfl rfl
    _ = (28919836241989717045204457659562 * 15961192371251597482693371894321 ^ 127) % 81129638414606681695789005143947 := pm_odd 19129464899147495623896882335985 255 81129638414606681695789005143947 45724339271545434417477054251858 127 15961192371251597482693371894321 28919836241989717045204457659562 rfl rfl rfl
    _ = (56872497437847006049432716806972 * 24314939254720789902407755530589 ^ 63) % 81129638414606681695789005143947 := pm_odd 15961192371251597482693371894321 127 81129638414606681695789005143947 28919836241989717045204457659562 63 24314939254720789902407755530589 56872497437847006049432716806972 rfl rfl rfl
    _ = (42951010149879752570388119057647 * 16804338897764091914788158349787 ^ 31) % 81129638414606681695789005143947 := pm_odd 24314939254720789902407755530589 63 81129638414606681695789005143947 56872497437847006049432716806972 31 16804338897764091914788158349787 42951010149879752570388119057647 rfl rfl rfl
    _ = (76271237495376719887282701717457 * 38303536384100573355854942479273 ^ 15) % 81129638414606681695789005143947 := pm_odd 16804338897764091914788158349787 31 81129638414606681695789005143947 42951010149879752570388119057647 15 38303536384100573355854942479273 76271237495376719887282701717457 rfl rfl rfl
    _ = (15344722583726350310637854926934 * 10537705982076479589277091934661 ^ 7) % 81129638414606681695789005143947 := pm_odd 38303536384100573355854942479273 15 81129638414606681695789005143947 76271237495376719887282701717457 7 10537705982076479589277091934661 15344722583726350310637854926934 rfl rfl rfl
    _ = (12991942751715265448447880362315 * 22867937849518010638980031017459 ^ 3) % 81129638414606681695789005143947 := pm_odd 10537705982076479589277091934661 7 81129638414606681695789005143947 15344722583726350310637854926934 3 22867937849518010638980031017459 12991942751715265448447880362315 rfl rfl rfl
    _ = (1386831425890712506417440358398 * 81129638414606105235036701720459 ^ 1) % 81129638414606681695789005143947 := pm_odd 22867937849518010638980031017459 3 81129638414606681695789005143947 12991942751715265448447880362315 1 81129638414606105235036701720459 1386831425890712506417440358398 rfl rfl rfl
    _ = (1 * 479232 ^ 0) % 81129638414606681695789005143947 := pm_odd 81129638414606105235036701720459 1 81129638414606681695789005143947 1386831425890712506417440358398 0 479232 1 rfl rfl rfl
    _ = 1 := by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 1 < 81129638414606681695789005143947)]

private theorem pow_p106_sub : (2 : Nat) ^ 15563346 % 81129638414606681695789005143947 = 18355125535806279544654049708610 := by
  calc (2 : Nat) ^ 15563346 % 81129638414606681695789005143947
      = (1 * (2 : Nat) ^ 15563346) % 81129638414606681695789005143947 := pm_start 2 15563346 81129638414606681695789005143947
    _ = (1 * 4 ^ 7781673) % 81129638414606681695789005143947 := pm_even 2 15563346 81129638414606681695789005143947 1 7781673 4 rfl rfl
    _ = (4 * 16 ^ 3890836) % 81129638414606681695789005143947 := pm_odd 4 7781673 81129638414606681695789005143947 1 3890836 16 4 rfl rfl rfl
    _ = (4 * 256 ^ 1945418) % 81129638414606681695789005143947 := pm_even 16 3890836 81129638414606681695789005143947 4 1945418 256 rfl rfl
    _ = (4 * 65536 ^ 972709) % 81129638414606681695789005143947 := pm_even 256 1945418 81129638414606681695789005143947 4 972709 65536 rfl rfl
    _ = (262144 * 4294967296 ^ 486354) % 81129638414606681695789005143947 := pm_odd 65536 972709 81129638414606681695789005143947 4 486354 4294967296 262144 rfl rfl rfl
    _ = (262144 * 18446744073709551616 ^ 243177) % 81129638414606681695789005143947 := pm_even 4294967296 486354 81129638414606681695789005143947 262144 243177 18446744073709551616 rfl rfl
    _ = (4835703278458516698824704 * 490733568 ^ 121588) % 81129638414606681695789005143947 := pm_odd 18446744073709551616 243177 81129638414606681695789005143947 262144 121588 490733568 4835703278458516698824704 rfl rfl rfl
    _ = (4835703278458516698824704 * 240819434762010624 ^ 60794) % 81129638414606681695789005143947 := pm_even 490733568 121588 81129638414606681695789005143947 4835703278458516698824704 60794 240819434762010624 rfl rfl
    _ = (4835703278458516698824704 * 67438331065120197200473416091218 ^ 30397) % 81129638414606681695789005143947 := pm_even 240819434762010624 60794 81129638414606681695789005143947 4835703278458516698824704 30397 67438331065120197200473416091218 rfl rfl
    _ = (404435278094651224528269606912 * 29650271610343777897966046349257 ^ 15198) % 81129638414606681695789005143947 := pm_odd 67438331065120197200473416091218 30397 81129638414606681695789005143947 4835703278458516698824704 15198 29650271610343777897966046349257 404435278094651224528269606912 rfl rfl rfl
    _ = (404435278094651224528269606912 * 17432386581218828694022446295830 ^ 7599) % 81129638414606681695789005143947 := pm_even 29650271610343777897966046349257 15198 81129638414606681695789005143947 404435278094651224528269606912 7599 17432386581218828694022446295830 rfl rfl
    _ = (59922699718192487898007565556435 * 24490659269954417287967658313230 ^ 3799) % 81129638414606681695789005143947 := pm_odd 17432386581218828694022446295830 7599 81129638414606681695789005143947 404435278094651224528269606912 3799 24490659269954417287967658313230 59922699718192487898007565556435 rfl rfl rfl
    _ = (14650401641315534811501007924171 * 31579063287901684235533919687228 ^ 1899) % 81129638414606681695789005143947 := pm_odd 24490659269954417287967658313230 3799 81129638414606681695789005143947 59922699718192487898007565556435 1899 31579063287901684235533919687228 14650401641315534811501007924171 rfl rfl rfl
    _ = (74073007506965802797976351943857 * 64212441997154910676668337690274 ^ 949) % 81129638414606681695789005143947 := pm_odd 31579063287901684235533919687228 1899 81129638414606681695789005143947 14650401641315534811501007924171 949 64212441997154910676668337690274 74073007506965802797976351943857 rfl rfl rfl
    _ = (7777421323563233663696144107153 * 46060500799560523842211318471058 ^ 474) % 81129638414606681695789005143947 := pm_odd 64212441997154910676668337690274 949 81129638414606681695789005143947 74073007506965802797976351943857 474 46060500799560523842211318471058 7777421323563233663696144107153 rfl rfl rfl
    _ = (7777421323563233663696144107153 * 47861664096745235197574273381602 ^ 237) % 81129638414606681695789005143947 := pm_even 46060500799560523842211318471058 474 81129638414606681695789005143947 7777421323563233663696144107153 237 47861664096745235197574273381602 rfl rfl
    _ = (54163592234160796028572904217548 * 40227593180864543444444770725759 ^ 118) % 81129638414606681695789005143947 := pm_odd 47861664096745235197574273381602 237 81129638414606681695789005143947 7777421323563233663696144107153 118 40227593180864543444444770725759 54163592234160796028572904217548 rfl rfl rfl
    _ = (54163592234160796028572904217548 * 60404194176215322042913591459371 ^ 59) % 81129638414606681695789005143947 := pm_even 40227593180864543444444770725759 118 81129638414606681695789005143947 54163592234160796028572904217548 59 60404194176215322042913591459371 rfl rfl
    _ = (64639723882944513562412353117089 * 17766561791020836697568245818018 ^ 29) % 81129638414606681695789005143947 := pm_odd 60404194176215322042913591459371 59 81129638414606681695789005143947 54163592234160796028572904217548 29 17766561791020836697568245818018 64639723882944513562412353117089 rfl rfl rfl
    _ = (66093943547175376379482658661946 * 58812159602834531361168264681919 ^ 14) % 81129638414606681695789005143947 := pm_odd 17766561791020836697568245818018 29 81129638414606681695789005143947 64639723882944513562412353117089 14 58812159602834531361168264681919 66093943547175376379482658661946 rfl rfl rfl
    _ = (66093943547175376379482658661946 * 61776421507562389655781171616657 ^ 7) % 81129638414606681695789005143947 := pm_even 58812159602834531361168264681919 14 81129638414606681695789005143947 66093943547175376379482658661946 7 61776421507562389655781171616657 rfl rfl
    _ = (38547839201384496685585407255405 * 4094821336353165187916474762472 ^ 3) % 81129638414606681695789005143947 := pm_odd 61776421507562389655781171616657 7 81129638414606681695789005143947 66093943547175376379482658661946 3 4094821336353165187916474762472 38547839201384496685585407255405 rfl rfl rfl
    _ = (45035654802194109065389485336823 * 79573869646413491502649738694939 ^ 1) % 81129638414606681695789005143947 := pm_odd 4094821336353165187916474762472 3 81129638414606681695789005143947 38547839201384496685585407255405 1 79573869646413491502649738694939 45035654802194109065389485336823 rfl rfl rfl
    _ = (18355125535806279544654049708610 * 6391404481989781594490200720053 ^ 0) % 81129638414606681695789005143947 := pm_odd 79573869646413491502649738694939 1 81129638414606681695789005143947 45035654802194109065389485336823 0 6391404481989781594490200720053 18355125535806279544654049708610 rfl rfl rfl
    _ = 18355125535806279544654049708610 := by rw [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt (by decide : 18355125535806279544654049708610 < 81129638414606681695789005143947)]

theorem pillar_v_pock_p106_is_prime : IsPrime p106 :=
  pillar_v_pock_pocklington_one 81129638414606681695789005143947 81129638414606681695789005143946 5212866077423626108151101 15563346 2 18355125535806279544654049708610 12799983154631235737790598292391 2895924377954113592905756657394
    (by decide) rfl rfl (by decide) prime_5212866077423626108151101 pow_p106_full pow_p106_sub rfl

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

private theorem pow_two_mul_odd_eq_neg_one (x p k : Nat) (hp : 2 ≤ p)
    (hx2 : (x * x) % p = p - 1) :
    x ^ (2 * (2 * k + 1)) % p = p - 1 := by
  rw [Nat.pow_mul, Nat.pow_two, ← pow_mod_base (x * x) p (2 * k + 1), hx2,
      neg_one_pow_odd p hp k]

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
  have he : p106 - 1 = 2 * (2 * 20282409603651670423947251285986 + 1) := by unfold p106; decide
  have hval : x ^ (p106 - 1) % p106 = p106 - 1 :=
    (congrArg (fun e => x ^ e % p106) he).trans
      (pow_two_mul_odd_eq_neg_one x p106 20282409603651670423947251285986 hp2 hx2)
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
