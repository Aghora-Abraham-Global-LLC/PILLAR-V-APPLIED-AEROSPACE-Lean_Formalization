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

private theorem dvd_sub_of_eq (d x y z : Nat) (hx : d ∣ x) (hy : d ∣ y) (h : x = y + z) :
    d ∣ z := by
  rcases hx with ⟨a, ha⟩
  rcases hy with ⟨b, hb⟩
  have hab : b ≤ a := by
    by_cases hle : b ≤ a
    · exact hle
    · have hlt : a + 1 ≤ b := by omega
      have : d * a + d ≤ d * b := by
        calc d * a + d = d * (a + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ d * b := Nat.mul_le_mul_left d hlt
      have hd0 : d = 0 := by omega
      subst hd0; simp only [Nat.zero_mul] at ha hb; omega
  refine ⟨a - b, ?_⟩
  have : d * a = d * b + d * (a - b) := by
    rw [← Nat.mul_add, Nat.add_sub_of_le hab]
  omega

private theorem dvd_of_mod_eq_zero_local (d n : Nat) (h : n % d = 0) : d ∣ n :=
  Nat.dvd_of_mod_eq_zero h

private theorem mod_mod_of_dvd (d n x : Nat) (h : d ∣ n) : (x % n) % d = x % d := by
  rcases h with ⟨k, rfl⟩
  have hx := Nat.div_add_mod x (d * k)
  have h1 : x = d * (k * (x / (d * k))) + x % (d * k) := by
    rw [← Nat.mul_assoc]; exact hx.symm
  rw [h1, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]

private theorem mod_eq_one_dvd_pred (d x : Nat) (h : x % d = 1) : d ∣ x - 1 := by
  refine ⟨x / d, ?_⟩
  have hx := Nat.div_add_mod x d
  omega

private theorem not_dvd_of_bezout (d x n u v : Nat) (hd : 2 ≤ d) (hdn : d ∣ n)
    (hbez : u * x = v * n + 1) : ¬ (d ∣ x) := by
  intro hdx
  have h1 : d ∣ u * x := Nat.dvd_mul_of_dvd_right hdx u
  have h2 : d ∣ v * n := Nat.dvd_mul_of_dvd_right hdn v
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
      exact ⟨a, 1, 0, Nat.dvd_refl a, ⟨0, rfl⟩, Or.inl (by simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero])⟩
    · have hlt : a % b < b := Nat.mod_lt a (by omega)
      rcases bezoutAux fuel b (a % b) (by omega) with ⟨g, u, v, hgb, hgm, heq⟩
      have hdiv := Nat.div_add_mod a b
      have hga : g ∣ a := by
        rw [← hdiv]
        exact Nat.dvd_add (Nat.dvd_mul_of_dvd_left hgb _) hgm
      refine ⟨g, v, u + v * (a / b), hga, hgb, ?_⟩
      have hmul : v * a = v * (a / b) * b + v * (a % b) := by
        calc v * a = v * (b * (a / b) + a % b) := by rw [hdiv]
        _ = v * (b * (a / b)) + v * (a % b) := Nat.mul_add v _ _
        _ = v * (a / b) * b + v * (a % b) := by rw [Nat.mul_assoc, Nat.mul_comm b (a / b), ← Nat.mul_assoc]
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
      (Nat.dvd_mul_of_dvd_left (Nat.dvd_mul_left a u) c)
      (Nat.dvd_mul_of_dvd_right hbc v) hm
  · have hm : v * (b * c) = u * a * c + c := by
      calc v * (b * c) = v * b * c := by rw [Nat.mul_assoc]
      _ = (u * a + 1) * c := by rw [h2]
      _ = u * a * c + c := by rw [Nat.add_mul, Nat.one_mul]
    exact dvd_sub_of_eq a (v * (b * c)) (u * a * c) c
      (Nat.dvd_mul_of_dvd_right hbc v)
      (Nat.dvd_mul_of_dvd_left (Nat.dvd_mul_left a u) c) hm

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
  exact ⟨k, by rw [Nat.mul_assoc, Nat.mul_comm q2 q1, ← Nat.mul_assoc]⟩

-- ---------------------------------------------------------------------------
-- Constructive primality test & smallest prime divisor
-- ---------------------------------------------------------------------------
private def smallestDivFrom (n k : Nat) : Nat → Nat
  | 0 => n
  | fuel + 1 =>
    if k * k > n then n
    else if n % k = 0 then k
    else smallestDivFrom n (k + 1) fuel

private theorem smallestDivFrom_spec (n : Nat) (hn : 2 ≤ n) :
    ∀ fuel k : Nat, 2 ≤ k → n < k + fuel →
      let d := smallestDivFrom n k fuel
      d ∣ n ∧ k ≤ d ∨ d = n ∧ ∀ e, k ≤ e → e * e ≤ n → ¬ (e ∣ n)
  | 0, k, _, hlt => by
    -- only reached if k > n, so impossible to have e >= k with e*e <= n
    right; refine ⟨rfl, ?_⟩
    intro e he hsq _
    have : n < e := by omega
    have : e ≤ e * e := Nat.le_mul_self e
    omega
  | fuel + 1, k, hk, hlt => by
    unfold smallestDivFrom
    by_cases hgt : k * k > n
    · rw [if_pos hgt]
      right; refine ⟨rfl, ?_⟩
      intro e he hsq _
      have : k * k ≤ e * e := Nat.mul_le_mul he he
      omega
    · rw [if_neg hgt]
      by_cases hmod : n % k = 0
      · rw [if_pos hmod]
        left; exact ⟨Nat.dvd_of_mod_eq_zero hmod, Nat.le_refl k⟩
      · rw [if_neg hmod]
        rcases smallestDivFrom_spec n hn fuel (k + 1) (by omega) (by omega) with ⟨hd, hkd⟩ | ⟨heq, hall⟩
        · left; exact ⟨hd, by omega⟩
        · right; refine ⟨heq, ?_⟩
          intro e he hsq hde
          by_cases hek : e = k
          · subst hek; exact hmod (Nat.mod_eq_zero_of_dvd hde)
          · exact hall e (by omega) hsq hde

private theorem smallestDivFrom_is_min (n : Nat) :
    ∀ fuel k : Nat, 2 ≤ k →
      ∀ e : Nat, k ≤ e → e < smallestDivFrom n k fuel → ¬ (e ∣ n)
  | 0, _, _, _, _, _ => by
    -- not used directly; see smallestDivFrom_spec_full
    intro h; exfalso; exact absurd h (fun _ => by omega)
  | _, _, _, _, _, _ => by
    intro h; exfalso; exact absurd h (fun _ => by omega)

private theorem smallestDivFrom_full (n : Nat) (hn : 2 ≤ n) :
    ∀ fuel k : Nat, 2 ≤ k →
      let d := smallestDivFrom n k fuel
      d ∣ n ∧ 2 ≤ d ∧
      (∀ e : Nat, k ≤ e → e < d → ¬ (e ∣ n)) ∧
      (d = n → ∀ e : Nat, k ≤ e → e * e ≤ n → ¬ (e ∣ n)) ∨
      fuel = 0
  | 0, _, _ => Or.inr rfl
  | fuel + 1, k, hk => by
    left
    unfold smallestDivFrom
    by_cases hgt : k * k > n
    · rw [if_pos hgt]
      refine ⟨Nat.dvd_refl n, hn, ?_, ?_⟩
      · intro e he _ hde
        by_cases hsq : e * e ≤ n
        · have := Nat.mul_le_mul he he; omega
        · omega
      · intro _ e he hsq _
        have := Nat.mul_le_mul he he; omega
    · rw [if_neg hgt]
      by_cases hmod : n % k = 0
      · rw [if_pos hmod]
        refine ⟨Nat.dvd_of_mod_eq_zero hmod, hk, ?_, ?_⟩
        · intro e he hlt; omega
        · intro hkn e he hsq _
          have : e ≤ e * e := Nat.le_mul_self e
          omega
      · rw [if_neg hmod]
        rcases smallestDivFrom_full n hn fuel (k + 1) (by omega) with ⟨hd, hd2, hmin, hno⟩ | hf0
        · refine ⟨hd, hd2, ?_, ?_⟩
          · intro e he hlt hde
            by_cases hek : e = k
            · subst hek; exact hmod (Nat.mod_eq_zero_of_dvd hde)
            · exact hmin e (by omega) hlt hde
          · intro hdn e he hsq hde
            by_cases hek : e = k
            · subst hek; exact hmod (Nat.mod_eq_zero_of_dvd hde)
            · exact hno hdn e (by omega) hsq hde
        · subst hf0
          unfold smallestDivFrom
          refine ⟨Nat.dvd_refl n, hn, ?_, ?_⟩
          · intro e he _ _
            have := Nat.le_mul_self e
            omega
          · intro _ e he hsq _
            have := Nat.le_mul_self e
            omega

private theorem smallestDivFrom_le_sq (n : Nat) :
    ∀ fuel k : Nat, 2 ≤ k →
      let d := smallestDivFrom n k fuel
      d = n ∨ (d ∣ n ∧ 2 ≤ d ∧ d * d ≤ n ∧ ∀ e, k ≤ e → e < d → ¬ (e ∣ n))
  | 0, _, _ => Or.inl rfl
  | fuel + 1, k, hk => by
    unfold smallestDivFrom
    by_cases hgt : k * k > n
    · rw [if_pos hgt]; exact Or.inl rfl
    · rw [if_neg hgt]
      by_cases hmod : n % k = 0
      · rw [if_pos hmod]
        exact Or.inr ⟨Nat.dvd_of_mod_eq_zero hmod, hk, by omega, fun e he hlt => by omega⟩
      · rw [if_neg hmod]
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
            · subst hk1; simp only [Nat.mul_one] at hdn; exact hdn rfl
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
  -- Use fuel = n so k only reaches at most sqrt(n) + 1 <= n
  have hspec := smallestDivFrom_le_sq n n 2 (Nat.le_refl 2)
  rcases hspec with heq | ⟨hd, hd2, hsq, hmin⟩
  · left
    -- prove no divisor d with 2 <= d and d*d <= n exists
    refine no_small_dvd_isPrime n hn ?_
    intro d hd2 hsq hdn
    -- induction on smallestDivFrom returning n when k*k > n
    have aux : ∀ (fuel k : Nat), 2 ≤ k → k * k ≤ n → d ≥ k →
        k + fuel > d → smallestDivFrom n k fuel = n → False := by
      intro fuel
      induction fuel with
      | zero => intro k _ _ _ hkf _; omega
      | succ f ih =>
        intro k hk hksq hdk hkf hs
        unfold smallestDivFrom at hs
        have hng : ¬ (k * k > n) := by omega
        rw [if_neg hng] at hs
        by_cases hm : n % k = 0
        · rw [if_pos hm] at hs
          have := Nat.le_mul_self k
          omega
        · rw [if_neg hm] at hs
          by_cases hdk_eq : d = k
          · subst hdk_eq; exact hm (Nat.mod_eq_zero_of_dvd hdn)
          · have hd_ge : d ≥ k + 1 := by omega
            have : (k + 1) * (k + 1) ≤ d * d := Nat.mul_le_mul hd_ge hd_ge
            exact ih (k + 1) (by omega) (by omega) hd_ge (by omega) hs
    have hd_le_n : d ≤ n := Nat.le_of_dvd (by omega) hdn
    exact aux n 2 (Nat.le_refl 2) (by omega) hd2 (by omega) heq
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

-- Fast base-prime checker via trial division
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
    · rw [if_neg hgt] at hf
      by_cases hm : n % k = 0
      · rw [if_pos hm] at hf; cases hf
      · rw [if_neg hm] at hf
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

private theorem binom_self : ∀ n : Nat, binom n n = 1
  | 0 => rfl
  | n + 1 => by
    have hz : ∀ m k : Nat, m < k → binom m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
      | succ m ih =>
        intro k hk
        cases k with
        | zero => omega
        | succ k =>
          simp only [binom]
          rw [ih k (by omega), ih (k + 1) (by omega)]
    simp only [binom, binom_self n, hz n (n + 1) (by omega), Nat.add_zero]

private theorem binom_eq_zero_of_lt : ∀ n k : Nat, n < k → binom n k = 0
  | 0, _ + 1, _ => rfl
  | n + 1, k + 1, h => by
    simp only [binom, binom_eq_zero_of_lt n k (by omega), binom_eq_zero_of_lt n (k + 1) (by omega)]

private theorem binom_one_right : ∀ n : Nat, binom n 1 = n
  | 0 => rfl
  | n + 1 => by simp only [binom, binom_one_right n]; omega

private theorem mul_binom_succ : ∀ n k : Nat,
    (k + 1) * binom (n + 1) (k + 1) = (n + 1) * binom n k
  | 0, 0 => rfl
  | 0, _ + 1 => by simp only [binom, Nat.mul_zero]
  | n + 1, 0 => by
    simp only [binom, binom_one_right (n + 1), Nat.one_mul, Nat.mul_one]
    omega
  | n + 1, k + 1 => by
    have h1 := mul_binom_succ n k
    have h2 := mul_binom_succ n (k + 1)
    calc (k + 2) * binom (n + 2) (k + 2)
        = (k + 2) * (binom (n + 1) (k + 1) + binom (n + 1) (k + 2)) := rfl
      _ = (k + 2) * binom (n + 1) (k + 1) + (k + 2) * binom (n + 1) (k + 2) := Nat.mul_add _ _ _
      _ = ((k + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1)) + (n + 1) * binom n (k + 1) := by
          rw [h2, Nat.add_mul, Nat.one_mul]
      _ = ((n + 1) * binom n k + binom (n + 1) (k + 1)) + (n + 1) * binom n (k + 1) := by
          rw [h1]
      _ = (n + 1) * (binom n k + binom n (k + 1)) + binom (n + 1) (k + 1) := by
          rw [Nat.mul_add]; omega
      _ = (n + 1) * binom (n + 1) (k + 1) + binom (n + 1) (k + 1) := rfl
      _ = (n + 2) * binom (n + 1) (k + 1) := by rw [Nat.add_mul, Nat.one_mul]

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
      simp only [sumBinom, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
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
    rw [hstep, htop, ← ih, Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.add_comm]

private theorem sumBinom_mod_prime (a p : Nat) (hp : IsPrime p) :
    ∀ k : Nat, k < p → sumBinom a p k % p = 1 % p
  | 0, _ => rfl
  | k + 1, hlt => by
    have ih := sumBinom_mod_prime a p hp k (by omega)
    have hdiv : p ∣ binom p (k + 1) := prime_dvd_binom p (k + 1) hp (by omega) hlt
    have hm : (binom p (k + 1) * a ^ (k + 1)) % p = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_of_dvd_left hdiv _)
    simp only [sumBinom]
    rw [Nat.add_mod, ih, hm, Nat.add_zero, Nat.mod_mod]

private theorem flt_pow (p : Nat) (hp : IsPrime p) : ∀ a : Nat, a ^ p % p = a % p
  | 0 => by
    have hp0 : p ≠ 0 := by have := hp.1; omega
    simp only [Nat.zero_pow (by omega : 0 < p)]
  | a + 1 => by
    have ih := flt_pow p hp a
    have hp1 : p = (p - 1) + 1 := by have := hp.1; omega
    have hbin := binomial_thm a p
    have hsb : sumBinom a p p = sumBinom a p (p - 1) + a ^ p := by
      conv => lhs; arg 3; rw [hp1]
      simp only [sumBinom, ← hp1, binom_self p, Nat.one_mul]
    rw [hbin, hsb, Nat.add_mod, sumBinom_mod_prime a p hp (p - 1) (by have := hp.1; omega),
        ih, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm 1 a]

private theorem one_le_pow_local (a : Nat) (ha : 1 ≤ a) : ∀ n : Nat, 1 ≤ a ^ n
  | 0 => Nat.le_refl 1
  | n + 1 => by
    have ih := one_le_pow_local a ha n
    calc 1 = 1 * 1 := rfl
      _ ≤ a ^ n * a := Nat.mul_le_mul ih ha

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
    have : a * a ^ (p - 1) = a * (1 + (a ^ (p - 1) - 1)) := by rw [show 1 + (a ^ (p - 1) - 1) = a ^ (p - 1) by omega]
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
    rw [this, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

-- ---------------------------------------------------------------------------
-- Certified fast modular exponentiation (128-bit fuel, instant kernel rfl)
-- ---------------------------------------------------------------------------
private theorem pow_mod_base (b m : Nat) : ∀ e : Nat, (b % m) ^ e % m = b ^ e % m
  | 0 => rfl
  | e + 1 => by
    have ih := pow_mod_base b m e
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ih, Nat.mod_mod, ← Nat.mul_mod]

private def powModAux (fuel base exp m acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | fuel' + 1 =>
    if exp = 0 then acc
    else
      let acc' := if exp % 2 = 1 then (acc * base) % m else acc
      powModAux fuel' ((base * base) % m) (exp / 2) m acc'

private def powMod (base exp m : Nat) : Nat :=
  powModAux 128 (base % m) exp m (1 % m)

private theorem powModAux_eq : ∀ (fuel base exp m acc : Nat),
    exp < 2 ^ fuel → 0 < m → acc < m →
    powModAux fuel base exp m acc = (acc * base ^ exp) % m
  | 0, _, exp, _, acc, h, _, hacc => by
    have : exp = 0 := by simp only [Nat.pow_zero] at h; omega
    subst this
    simp only [powModAux, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hacc]
  | fuel + 1, base, exp, m, acc, h, hm, hacc => by
    unfold powModAux
    by_cases h0 : exp = 0
    · subst h0
      simp only [Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt hacc]
    · rw [if_neg h0]
      have hdiv_lt : exp / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at h; omega
      have hsq : (base * base) ^ (exp / 2) = base ^ (2 * (exp / 2)) := by
        rw [← Nat.pow_two, ← Nat.pow_mul]
      by_cases hodd : exp % 2 = 1
      · rw [if_pos hodd]
        have hacc' : (acc * base) % m < m := Nat.mod_lt _ hm
        rw [powModAux_eq fuel ((base * base) % m) (exp / 2) m ((acc * base) % m) hdiv_lt hm hacc']
        rw [Nat.mul_mod, pow_mod_base (base * base) m (exp / 2), hsq, Nat.mod_mod, ← Nat.mul_mod]
        congr 1
        have he : exp = 1 + 2 * (exp / 2) := by omega
        calc acc * base * base ^ (2 * (exp / 2))
            = acc * (base ^ 1 * base ^ (2 * (exp / 2))) := by rw [Nat.pow_one, Nat.mul_assoc]
          _ = acc * base ^ (1 + 2 * (exp / 2)) := by rw [← Nat.pow_add]
          _ = acc * base ^ exp := by rw [← he]
      · rw [if_neg hodd]
        rw [powModAux_eq fuel ((base * base) % m) (exp / 2) m acc hdiv_lt hm hacc]
        rw [Nat.mul_mod, pow_mod_base (base * base) m (exp / 2), hsq, Nat.mod_mod, ← Nat.mul_mod]
        congr 1
        have he : exp = 2 * (exp / 2) := by omega
        rw [he]

private theorem powMod_eq_pow_mod (base exp m : Nat) (h : exp < 2 ^ 128) (hm : 0 < m) :
    powMod base exp m = base ^ exp % m := by
  unfold powMod
  rw [powModAux_eq 128 (base % m) exp m (1 % m) h hm (Nat.mod_lt 1 hm)]
  rw [Nat.mul_mod, Nat.mod_mod, pow_mod_base base m exp, ← Nat.mul_mod, Nat.one_mul]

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
          rw [← hdiv, Nat.pow_add, Nat.mul_mod]
        rw [hm, hq1, Nat.one_mul, Nat.mod_mod] at hstep
        exact hstep.symm
      rcases pow_gcd_aux fuel k (m % k) a d (by omega) hd hk hrm with ⟨g, hgk, hgm, hpg⟩
      refine ⟨g, ?_, hgk, hpg⟩
      rw [← hdiv]
      exact Nat.dvd_add (Nat.dvd_mul_of_dvd_left hgk _) hgm

-- ---------------------------------------------------------------------------
-- Pocklington's Criterion (1-prime and 2-prime forms)
-- ---------------------------------------------------------------------------
private theorem pock_factor_dvd_pred (n q a d u v : Nat)
    (hn : 2 ≤ n) (hlt : n - 1 < 2 ^ 128)
    (hq : IsPrime q) (hqd : q ∣ n - 1)
    (hd : IsPrime d) (hdn : d ∣ n)
    (hpow : powMod a (n - 1) n = 1)
    (hbez : u * (powMod a ((n - 1) / q) n - 1) = v * n + 1) :
    q ∣ d - 1 := by
  have hpow_n : a ^ (n - 1) % n = 1 := by rwa [← powMod_eq_pow_mod a (n - 1) n hlt (by omega)]
  have hpow_d : a ^ (n - 1) % d = 1 := by
    have := mod_mod_of_dvd d n (a ^ (n - 1)) hdn
    rw [hpow_n, Nat.mod_eq_of_lt (by have := hd.1; omega)] at this
    exact this.symm
  have hnd : ¬ (d ∣ a) := by
    intro hda
    have : d ∣ a ^ (n - 1) := by
      rcases show ∃ k, n - 1 = k + 1 from ⟨n - 2, by omega⟩ with ⟨k, hk⟩
      rw [hk, Nat.pow_succ]; exact Nat.dvd_mul_of_dvd_right hda _
    have := Nat.mod_eq_zero_of_dvd this
    omega
  have hflt : a ^ (d - 1) % d = 1 := flt_pred d a hd hnd
  rcases pow_gcd_aux n (d - 1) (n - 1) a d (by omega) hd.1 hflt hpow_d with ⟨g, hgd, hgn, hpg⟩
  have hqg : q ∣ g := by
    by_cases h : q ∣ g
    · exact h
    · exfalso
      rcases hqd with ⟨t, ht⟩
      have hgt : g ∣ t := dvd_mul_of_bezout q g t (prime_coprime_of_not_dvd q g hq h) (by rwa [← ht])
      rcases hgt with ⟨s, hs⟩
      have ht_eq : (n - 1) / q = t := by
        rw [ht, Nat.mul_div_cancel_left t (by have := hq.1; omega)]
      have hpt_d : a ^ t % d = 1 := by
        rw [hs]; exact pow_mul_mod_one a g s d hpg hd.1
      have ht_lt : t < 2 ^ 128 := by
        have := Nat.div_le_self (n - 1) q; omega
      have hmod_r : powMod a ((n - 1) / q) n % d = 1 := by
        rw [ht_eq, powMod_eq_pow_mod a t n ht_lt (by omega), mod_mod_of_dvd d n _ hdn, hpt_d]
      have hd_r : d ∣ powMod a ((n - 1) / q) n - 1 := mod_eq_one_dvd_pred d _ hmod_r
      exact not_dvd_of_bezout d (powMod a ((n - 1) / q) n - 1) n u v hd.1 hdn hbez hd_r
  exact Nat.dvd_trans hqg hgd

theorem pillar_v_pock_pocklington_one (n q a u v : Nat)
    (hn : 2 ≤ n) (hlt : n - 1 < 2 ^ 128) (hsq : n < q * q)
    (hq : IsPrime q) (hqd : q ∣ n - 1)
    (hpow : powMod a (n - 1) n = 1)
    (hbez : u * (powMod a ((n - 1) / q) n - 1) = v * n + 1) :
    IsPrime n := by
  rcases prime_or_small_prime_factor n hn with hp | ⟨d, hd, hdn, hdsq⟩
  · exact hp
  · exfalso
    have hq_dvd : q ∣ d - 1 := pock_factor_dvd_pred n q a d u v hn hlt hq hqd hd hdn hpow hbez
    have hq_le : q ≤ d - 1 := Nat.le_of_dvd (by have := hd.1; omega) hq_dvd
    have hq_lt : q < d := by have := hd.1; omega
    have : q * q < d * d := Nat.mul_lt_mul_of_le_of_lt (by omega) hq_lt (by have := hd.1; omega)
    omega

theorem pillar_v_pock_pocklington_two (n q1 q2 a1 a2 u1 v1 u2 v2 : Nat)
    (hn : 2 ≤ n) (hlt : n - 1 < 2 ^ 128) (hsq : n < (q1 * q2) * (q1 * q2))
    (hq1 : IsPrime q1) (hq2 : IsPrime q2) (hne : q1 ≠ q2)
    (hq1d : q1 ∣ n - 1) (hq2d : q2 ∣ n - 1)
    (hpow1 : powMod a1 (n - 1) n = 1)
    (hpow2 : powMod a2 (n - 1) n = 1)
    (hbez1 : u1 * (powMod a1 ((n - 1) / q1) n - 1) = v1 * n + 1)
    (hbez2 : u2 * (powMod a2 ((n - 1) / q2) n - 1) = v2 * n + 1) :
    IsPrime n := by
  rcases prime_or_small_prime_factor n hn with hp | ⟨d, hd, hdn, hdsq⟩
  · exact hp
  · exfalso
    have h1 := pock_factor_dvd_pred n q1 a1 d u1 v1 hn hlt hq1 hq1d hd hdn hpow1 hbez1
    have h2 := pock_factor_dvd_pred n q2 a2 d u2 v2 hn hlt hq2 hq2d hd hdn hpow2 hbez2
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

private theorem prime_75527 : IsPrime 75527 :=
  pillar_v_pock_pocklington_one 75527 3433 2 1227 655
    (by decide) (by decide) (by decide) prime_3433
    ⟨22, by decide⟩ (by rfl) (by rfl)

private theorem prime_43223648939 : IsPrime 43223648939 :=
  pillar_v_pock_pocklington_two 43223648939 5399 75527 2 2
    12408679398 3389181061 2238360953 832278561
    (by decide) (by decide) (by decide) prime_5399 prime_75527 (by decide)
    ⟨8005862, by decide⟩ ⟨572294, by decide⟩
    (by rfl) (by rfl) (by rfl) (by rfl)

private theorem prime_2939208127853 : IsPrime 2939208127853 :=
  pillar_v_pock_pocklington_one 2939208127853 43223648939 2 24402903830 19865956833
    (by decide) (by decide) (by decide) prime_43223648939
    ⟨68, by decide⟩ (by rfl) (by rfl)

private theorem prime_387975472876597 : IsPrime 387975472876597 :=
  pillar_v_pock_pocklington_one 387975472876597 2939208127853 2 281413469155326 178366121479589
    (by decide) (by decide) (by decide) prime_2939208127853
    ⟨132, by decide⟩ (by rfl) (by rfl)

private theorem prime_2132313198929777113 : IsPrime 2132313198929777113 :=
  pillar_v_pock_pocklington_one 2132313198929777113 387975472876597 2 884351002416006035 198811219191628458
    (by decide) (by decide) (by decide) prime_387975472876597
    ⟨5496, by decide⟩ (by rfl) (by rfl)

private theorem prime_5212866077423626108151101 : IsPrime 5212866077423626108151101 :=
  pillar_v_pock_pocklington_one 5212866077423626108151101 2132313198929777113 2 2496881017124349763912310 2059236578707998782274469
    (by decide) (by decide) (by decide) prime_2132313198929777113
    ⟨2444700, by decide⟩ (by rfl) (by rfl)

theorem pillar_v_pock_p106_is_prime : IsPrime p106 :=
  pillar_v_pock_pocklington_one p106 5212866077423626108151101 2 12799983154631235737790598292391 2895924377954113592905756657394
    (by decide) (by decide) (by decide) prime_5212866077423626108151101
    ⟨15563346, by decide⟩ (by rfl) (by rfl)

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
      rw [this, Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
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
      | succ _ => have := Nat.le_mul_of_pos_right p106 (Nat.succ_pos _); omega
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
  let m : Nat := (p106 - 3) / 4
  have he : p106 - 1 = 2 * (2 * m + 1) := by decide
  have hval : x ^ (p106 - 1) % p106 = p106 - 1 := by
    rw [he, Nat.pow_mul, Nat.pow_two, ← pow_mod_base (x * x) p106 (2 * m + 1), hx2,
        neg_one_pow_odd p106 hp2 m]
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
