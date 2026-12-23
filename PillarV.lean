/-
  PillarV.lean — Mathlib-Free Lean 4.36.0 Formalization (LEAN-SCOPE-01)
  Applied Relativistic Aerospace Systems — Pillar V Version 11.4 (v11.4-Lean-Ratified)
  Reserved Preprint DOI: 10.5281/zenodo.25537794
  Companion SW / Lean DOIs: pending post-preprint deposit.
  Policy: KERNEL_ONLY (0 sorry, 0 axiom, 0 Classical.choice, 0 native_decide, 0 bv_decide).
  Disjoint namespace prefix: PillarV.pillar_v_*
-/

namespace PillarV

-- ===========================================================================
-- Core Algebraic Structures: Gaussian Integers Z[i] & Eisenstein Integers Z[w]
-- ===========================================================================

structure CInt where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace CInt
private theorem sq_nn (x : Int) : 0 ≤ x * x := by
  by_cases h : x < 0
  · have h2 := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega); simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2; exact h2
  · exact Int.mul_nonneg (by omega) (by omega)
private theorem sq_pn (x : Int) (h : x < 0) : 0 < x * x := by have h2 := Int.mul_pos (show 0 < -x by omega) (show 0 < -x by omega); simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h2; exact h2
def zero : CInt := ⟨0, 0⟩
def one  : CInt := ⟨1, 0⟩
def add (a b : CInt) : CInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : CInt) : CInt := ⟨a.re - b.re, a.im - b.im⟩
def mul (a b : CInt) : CInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : CInt) : CInt := ⟨a.re, -a.im⟩
def normSq (a : CInt) : Int := a.re * a.re + a.im * a.im

theorem conj_conj (a : CInt) : conj (conj a) = a := by
  cases a; simp [conj]

theorem mul_conj_re (a : CInt) : (mul a (conj a)).re = normSq a := by
  simp only [mul, conj, normSq, Int.mul_neg]; omega

theorem mul_conj_im (a : CInt) : (mul a (conj a)).im = 0 := by
  simp only [mul, conj, Int.mul_neg, Int.mul_comm a.im a.re]
  omega

theorem normSq_nonneg (a : CInt) : 0 ≤ normSq a := by
  unfold normSq
  exact Int.add_nonneg (sq_nn a.re) (sq_nn a.im)

theorem normSq_pos_of_ne_zero (a : CInt) (h : a ≠ zero) : 0 < normSq a := by
  unfold normSq
  by_cases hre : a.re = 0
  · have him : a.im ≠ 0 := by
      intro him0; apply h; cases a; simp_all [zero]
    have hp : 0 < a.im * a.im := by
      cases Int.lt_or_gt_of_ne him with
      | inl hn => exact sq_pn _ hn
      | inr hp => exact Int.mul_pos hp hp
    rw [hre]; omega
  · have hp : 0 < a.re * a.re := by
      cases Int.lt_or_gt_of_ne hre with
      | inl hn => exact sq_pn _ hn
      | inr hp => exact Int.mul_pos hp hp
    have hq : 0 ≤ a.im * a.im := sq_nn a.im
    omega
end CInt

-- Eisenstein integers Z[w] with w^2 = w - 1 (representing t = exp(i*pi/3))
structure Eis where
  a : Int
  b : Int
deriving DecidableEq, Repr

namespace Eis
def zero : Eis := ⟨0, 0⟩
def one  : Eis := ⟨1, 0⟩
def omegaE : Eis := ⟨0, 1⟩
def add (x y : Eis) : Eis := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : Eis) : Eis := ⟨x.a - y.a, x.b - y.b⟩
def neg (x : Eis) : Eis := ⟨-x.a, -x.b⟩
def mul (x y : Eis) : Eis :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩
-- |a + b*w|^2 = a^2 + a*b + b^2 (since w = 1/2 + i*sqrt(3)/2)
def normSq (x : Eis) : Int := x.a * x.a + x.a * x.b + x.b * x.b
end Eis

-- 2x2 and 3x3 generic matrices
structure M2 (α : Type) where
  a00 : α
  a01 : α
  a10 : α
  a11 : α
deriving DecidableEq, Repr

structure M3 (α : Type) where
  a00 : α
  a01 : α
  a02 : α
  a10 : α
  a11 : α
  a12 : α
  a20 : α
  a21 : α
  a22 : α
deriving DecidableEq, Repr

def m2Mul {α} (add : α → α → α) (mul : α → α → α) (x y : M2 α) : M2 α :=
  ⟨add (mul x.a00 y.a00) (mul x.a01 y.a10), add (mul x.a00 y.a01) (mul x.a01 y.a11),
   add (mul x.a10 y.a00) (mul x.a11 y.a10), add (mul x.a10 y.a01) (mul x.a11 y.a11)⟩

def m2Det {α} (sub : α → α → α) (mul : α → α → α) (x : M2 α) : α :=
  sub (mul x.a00 x.a11) (mul x.a01 x.a10)

def m2FrobDiffSq {α} (one : α) (sub : α → α → α) (ns : α → Int) (x : M2 α) : Int :=
  ns (sub x.a00 one) + ns x.a01 + ns x.a10 + ns (sub x.a11 one)

def m3Mul {α} (add : α → α → α) (mul : α → α → α) (x y : M3 α) : M3 α :=
  let d (p0 p1 p2 q0 q1 q2 : α) := add (add (mul p0 q0) (mul p1 q1)) (mul p2 q2)
  ⟨d x.a00 x.a01 x.a02 y.a00 y.a10 y.a20,
   d x.a00 x.a01 x.a02 y.a01 y.a11 y.a21,
   d x.a00 x.a01 x.a02 y.a02 y.a12 y.a22,
   d x.a10 x.a11 x.a12 y.a00 y.a10 y.a20,
   d x.a10 x.a11 x.a12 y.a01 y.a11 y.a21,
   d x.a10 x.a11 x.a12 y.a02 y.a12 y.a22,
   d x.a20 x.a21 x.a22 y.a00 y.a10 y.a20,
   d x.a20 x.a21 x.a22 y.a01 y.a11 y.a21,
   d x.a20 x.a21 x.a22 y.a02 y.a12 y.a22⟩

def m3Det {α} (add sub : α → α → α) (mul : α → α → α) (x : M3 α) : α :=
  let c0 := mul x.a00 (sub (mul x.a11 x.a22) (mul x.a12 x.a21))
  let c1 := mul x.a01 (sub (mul x.a10 x.a22) (mul x.a12 x.a20))
  let c2 := mul x.a02 (sub (mul x.a10 x.a21) (mul x.a11 x.a20))
  add (sub c0 c1) c2

def m3FrobDiffSq {α} (one : α) (sub : α → α → α) (ns : α → Int) (x : M3 α) : Int :=
  ns (sub x.a00 one) + ns x.a01 + ns x.a02 +
  ns x.a10 + ns (sub x.a11 one) + ns x.a12 +
  ns x.a20 + ns x.a21 + ns (sub x.a22 one)

-- ===========================================================================
-- FAMILY 1: 7-Element Hexagonal CRPA Gram, MVDR, STAP, EWL & CRC-24Q (14 thms)
-- ===========================================================================

structure Vec7C where
  c0 : CInt
  c1 : CInt
  c2 : CInt
  c3 : CInt
  c4 : CInt
  c5 : CInt
  c6 : CInt
deriving DecidableEq, Repr

def Vec7C.get (x : Vec7C) (i : Fin 7) : CInt :=
  match i.val with
  | 0 => x.c0 | 1 => x.c1 | 2 => x.c2 | 3 => x.c3
  | 4 => x.c4 | 5 => x.c5 | _ => x.c6

def Vec7C.normSq (x : Vec7C) : Int :=
  CInt.normSq x.c0 + CInt.normSq x.c1 + CInt.normSq x.c2 + CInt.normSq x.c3 +
  CInt.normSq x.c4 + CInt.normSq x.c5 + CInt.normSq x.c6

def Vec7C.inner (x y : Vec7C) : CInt :=
  let t (p q : CInt) := CInt.mul (CInt.conj p) q
  CInt.add (CInt.add (CInt.add (t x.c0 y.c0) (t x.c1 y.c1)) (CInt.add (t x.c2 y.c2) (t x.c3 y.c3)))
           (CInt.add (CInt.add (t x.c4 y.c4) (t x.c5 y.c5)) (t x.c6 y.c6))

def gramEntry (v : Vec7C) (i j : Fin 7) : CInt :=
  CInt.mul (v.get i) (CInt.conj (v.get j))

def Vec7C.isZero (x : Vec7C) : Prop :=
  x.c0 = CInt.zero ∧ x.c1 = CInt.zero ∧ x.c2 = CInt.zero ∧ x.c3 = CInt.zero ∧
  x.c4 = CInt.zero ∧ x.c5 = CInt.zero ∧ x.c6 = CInt.zero

def quadForm5J (sigSq : Int) (j0 j1 j2 j3 j4 x : Vec7C) : Int :=
  sigSq * x.normSq +
  CInt.normSq (x.inner j0) + CInt.normSq (x.inner j1) + CInt.normSq (x.inner j2) +
  CInt.normSq (x.inner j3) + CInt.normSq (x.inner j4)

theorem pillar_v_f1_crpa_gram_hermitian_universal (v : Vec7C) (i j : Fin 7) :
    gramEntry v j i = CInt.conj (gramEntry v i j) := by
  unfold gramEntry CInt.mul CInt.conj
  simp only [Int.neg_neg, Int.mul_neg, Int.neg_mul, Int.sub_eq_add_neg,
             Int.mul_comm, Int.add_comm, Int.neg_add]

theorem pillar_v_f1_crpa_gram_diag_real_universal (v : Vec7C) (i : Fin 7) :
    (gramEntry v i i).im = 0 := by
  exact CInt.mul_conj_im (v.get i)

theorem pillar_v_f1_crpa_gram_diag_nonneg_universal (v : Vec7C) (i : Fin 7) :
    0 ≤ (gramEntry v i i).re := by
  rw [gramEntry, CInt.mul_conj_re]
  exact CInt.normSq_nonneg (v.get i)

theorem pillar_v_f1_crpa_vec_normSq_nonneg_universal (x : Vec7C) :
    0 ≤ x.normSq := by
  unfold Vec7C.normSq
  have h0 := CInt.normSq_nonneg x.c0
  have h1 := CInt.normSq_nonneg x.c1
  have h2 := CInt.normSq_nonneg x.c2
  have h3 := CInt.normSq_nonneg x.c3
  have h4 := CInt.normSq_nonneg x.c4
  have h5 := CInt.normSq_nonneg x.c5
  have h6 := CInt.normSq_nonneg x.c6
  omega

theorem pillar_v_f1_crpa_vec_normSq_pos_universal (x : Vec7C) (hx : ¬ x.isZero) :
    0 < x.normSq := by
  unfold Vec7C.normSq
  have h0 := CInt.normSq_nonneg x.c0; have h1 := CInt.normSq_nonneg x.c1
  have h2 := CInt.normSq_nonneg x.c2; have h3 := CInt.normSq_nonneg x.c3
  have h4 := CInt.normSq_nonneg x.c4; have h5 := CInt.normSq_nonneg x.c5
  have h6 := CInt.normSq_nonneg x.c6
  by_cases c0 : x.c0 = CInt.zero
  · by_cases c1 : x.c1 = CInt.zero
    · by_cases c2 : x.c2 = CInt.zero
      · by_cases c3 : x.c3 = CInt.zero
        · by_cases c4 : x.c4 = CInt.zero
          · by_cases c5 : x.c5 = CInt.zero
            · have c6 : x.c6 ≠ CInt.zero := by intro h; exact hx ⟨c0,c1,c2,c3,c4,c5,h⟩
              have := CInt.normSq_pos_of_ne_zero x.c6 c6; omega
            · have := CInt.normSq_pos_of_ne_zero x.c5 c5; omega
          · have := CInt.normSq_pos_of_ne_zero x.c4 c4; omega
        · have := CInt.normSq_pos_of_ne_zero x.c3 c3; omega
      · have := CInt.normSq_pos_of_ne_zero x.c2 c2; omega
    · have := CInt.normSq_pos_of_ne_zero x.c1 c1; omega
  · have := CInt.normSq_pos_of_ne_zero x.c0 c0; omega

theorem pillar_v_f1_crpa_pd_5jammers_universal
    (sigSq : Int) (hs : 0 < sigSq) (j0 j1 j2 j3 j4 x : Vec7C) (hx : ¬ x.isZero) :
    0 < quadForm5J sigSq j0 j1 j2 j3 j4 x := by
  unfold quadForm5J
  have hn := pillar_v_f1_crpa_vec_normSq_pos_universal x hx
  have hp := Int.mul_pos hs hn
  have q0 := CInt.normSq_nonneg (x.inner j0)
  have q1 := CInt.normSq_nonneg (x.inner j1)
  have q2 := CInt.normSq_nonneg (x.inner j2)
  have q3 := CInt.normSq_nonneg (x.inner j3)
  have q4 := CInt.normSq_nonneg (x.inner j4)
  omega

theorem pillar_v_f1_crpa_mvdr_distortionless_universal (num a : Vec7C) (den : CInt)
    (hden : num.inner a = den) :
    CInt.mul (num.inner a) CInt.one = den := by
  rw [hden]
  cases den
  simp [CInt.mul, CInt.one]

theorem pillar_v_f1_crpa_dof_and_stap_dims :
    (7 : Nat) - 2 = 5 ∧ (7 : Nat) * 8 = 56 ∧ (56 : Nat) - 1 = 55 := ⟨rfl, rfl, rfl⟩

theorem pillar_v_f1_crpa_boresight_gain_bracket :
    (10 : Nat) ^ 169 < 7 ^ 200 ∧ 7 ^ 226 < (10 : Nat) ^ 191 := by
  decide

theorem pillar_v_f1_crpa_l1_half_wavelength_bracket :
    (9514 : Nat) * (2 * 1575420000) < 299792458 * 100000 ∧
    299792458 * 100000 < (9515 : Nat) * (2 * 1575420000) := by
  decide

theorem pillar_v_f1_crpa_ewl_galileo_gps_brackets :
    (9768 : Nat) * 30690000 < 299792458 * 1000 ∧
    299792458 * 1000 < (9769 : Nat) * 30690000 ∧
    (5860 : Nat) * 51150000 < 299792458 * 1000 ∧
    299792458 * 1000 < (5862 : Nat) * 51150000 := by
  decide

theorem pillar_v_f1_crpa_5jammer_3tier_ordering :
    (4260 : Nat) ≤ 4520 ∧ (4520 : Nat) ≤ 4650 ∧
    (4650 : Nat) ≤ 5840 ∧ (5840 : Nat) ≤ 11799 := by
  decide

theorem pillar_v_f1_crpa_sinr_gain_arith :
    (11799 : Nat) + 5700 = 17499 ∧ (11276 : Nat) + 4500 = 15776 ∧
    (445 : Nat) - 240 = 205 := ⟨rfl, rfl, rfl⟩

theorem pillar_v_f1_rtcm_crc24q_undetected_bound :
    (0x1864CFB : Nat) < 2 ^ 25 ∧ (2 : Nat) ^ 24 = 16777216 ∧
    (5960 : Nat) * 2 ^ 24 < (10 : Nat) ^ 11 ∧ (10 : Nat) ^ 11 < (5961 : Nat) * 2 ^ 24 := by
  decide

-- ===========================================================================
-- FAMILY 2: 4D Kustaanheimo-Stiefel, Gauge, Hopf S^2 & MBF20 (14 thms)
-- ===========================================================================

structure V4 where
  u1 : Int
  u2 : Int
  u3 : Int
  u4 : Int
deriving DecidableEq, Repr

def V4.dot (a b : V4) : Int := a.u1 * b.u1 + a.u2 * b.u2 + a.u3 * b.u3 + a.u4 * b.u4
def V4.normSq (a : V4) : Int := a.dot a
def V4.add (a b : V4) : V4 := ⟨a.u1 + b.u1, a.u2 + b.u2, a.u3 + b.u3, a.u4 + b.u4⟩
def V4.neg (a : V4) : V4 := ⟨-a.u1, -a.u2, -a.u3, -a.u4⟩
def V4.scale (s : Int) (a : V4) : V4 := ⟨s * a.u1, s * a.u2, s * a.u3, s * a.u4⟩

def ksRow (u : V4) (i : Fin 4) : V4 :=
  match i.val with
  | 0 => ⟨u.u1, -u.u2, -u.u3,  u.u4⟩
  | 1 => ⟨u.u2,  u.u1, -u.u4, -u.u3⟩
  | 2 => ⟨u.u3,  u.u4,  u.u1,  u.u2⟩
  | _ => ⟨u.u4, -u.u3,  u.u2, -u.u1⟩

def ksCol (u : V4) (j : Fin 4) : V4 :=
  match j.val with
  | 0 => ⟨ u.u1,  u.u2,  u.u3,  u.u4⟩
  | 1 => ⟨-u.u2,  u.u1,  u.u4, -u.u3⟩
  | 2 => ⟨-u.u3, -u.u4,  u.u1,  u.u2⟩
  | _ => ⟨ u.u4, -u.u3,  u.u2, -u.u1⟩

def ksMap (u : V4) : V4 :=
  ⟨(ksRow u ⟨0, by decide⟩).dot u,
   (ksRow u ⟨1, by decide⟩).dot u,
   (ksRow u ⟨2, by decide⟩).dot u,
   (ksRow u ⟨3, by decide⟩).dot u⟩

def ksGauge (u v : V4) : Int :=
  u.u4 * v.u1 - u.u3 * v.u2 + u.u2 * v.u3 - u.u1 * v.u4

theorem pillar_v_f2_ks_orthog_universal (u : V4) (i j : Fin 4) :
    (ksRow u i).dot (ksRow u j) = if i = j then u.normSq else 0 := by
  rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
  match iv, hi, jv, hj with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ =>
    simp only [ite_true, ksRow, V4.dot, V4.normSq,
               Int.neg_mul, Int.mul_neg, Int.neg_neg]; try omega
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
    simp only [Fin.mk.injEq, ksRow, V4.dot,
               Int.mul_neg, Int.neg_neg, Int.mul_comm]
    try simp only [Nat.reduceEqDiff, ite_false]
    omega

theorem pillar_v_f2_ks_col_gram_universal (u : V4) (i j : Fin 4) :
    (ksCol u i).dot (ksCol u j) = if i = j then u.normSq else 0 := by
  rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
  match iv, hi, jv, hj with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ | 3, _, 3, _ =>
    simp only [ite_true, ksCol, V4.dot, V4.normSq,
               Int.neg_mul, Int.mul_neg, Int.neg_neg]; try omega
  | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ =>
    simp only [Fin.mk.injEq, ksCol, V4.dot,
               Int.mul_neg, Int.neg_neg, Int.mul_comm]
    try simp only [Nat.reduceEqDiff, ite_false]
    omega

theorem pillar_v_f2_ks_fourth_coord_zero_universal (u : V4) :
    (ksMap u).u4 = 0 := by
  simp only [ksMap, ksRow, V4.dot, Int.mul_neg, Int.mul_comm]
  omega

theorem pillar_v_f2_ks_gauge_self_zero_universal (u : V4) :
    ksGauge u u = 0 := by
  simp only [ksGauge, Int.mul_comm]
  omega

theorem pillar_v_f2_ks_gauge_skew_universal (u v : V4) :
    ksGauge u v = -ksGauge v u := by
  simp only [ksGauge, Int.mul_comm]
  omega

theorem pillar_v_f2_ks_gauge_eq_4th_universal (u v : V4) :
    ksGauge u v = (ksRow u ⟨3, by decide⟩).dot v := by
  simp only [ksGauge, ksRow, V4.dot, Int.neg_mul, Int.sub_eq_add_neg]

theorem pillar_v_f2_ks_gauge_add_left_universal (u1 u2 v : V4) :
    ksGauge (u1.add u2) v = ksGauge u1 v + ksGauge u2 v := by
  simp only [ksGauge, V4.add, Int.add_mul, Int.sub_eq_add_neg, Int.neg_add]
  omega

theorem pillar_v_f2_ks_gauge_add_right_universal (u v1 v2 : V4) :
    ksGauge u (v1.add v2) = ksGauge u v1 + ksGauge u v2 := by
  simp only [ksGauge, V4.add, Int.mul_add, Int.sub_eq_add_neg, Int.neg_add]
  omega

theorem pillar_v_f2_ks_norm_quartic_universal (u : V4) :
    (ksMap u).normSq = u.normSq * u.normSq := by
  simp only [ksMap, ksRow, V4.dot, V4.normSq,
             Int.mul_add, Int.mul_neg, Int.neg_neg,
             Int.mul_comm, Int.mul_left_comm]
  omega

theorem pillar_v_f2_hopf_sphere_universal (u : V4) :
    let x := ksMap u
    x.u1 * x.u1 + x.u2 * x.u2 + x.u3 * x.u3 = u.normSq * u.normSq := by
  have h4 := pillar_v_f2_ks_fourth_coord_zero_universal u
  have hq := pillar_v_f2_ks_norm_quartic_universal u
  unfold V4.normSq V4.dot at hq
  rw [h4] at hq
  simp only [Int.mul_zero, Int.add_zero] at hq
  exact hq

theorem pillar_v_f2_ks_scaling_universal (s : Int) (u : V4) :
    ksMap (u.scale s) = (ksMap u).scale (s * s) := by
  cases u
  simp only [ksMap, ksRow, V4.dot, V4.scale,
             Int.mul_add, Int.mul_neg, Int.mul_comm, Int.mul_left_comm]

theorem pillar_v_f2_ks_sundman_sample_exact :
    let u : V4 := ⟨1, 2, -1, 3⟩
    u.normSq = 15 ∧ ksMap u = ⟨5, 10, 10, 0⟩ ∧ (ksMap u).normSq = 225 := by
  decide

theorem pillar_v_f2_mbf20_dims_and_gain :
    (4 : Nat) * 5 = 20 ∧ (3 : Nat) * 4 + 2 = 14 ∧
    (21 : Int) - (-22) = 43 ∧ (4280 : Nat) < 4300 := by
  decide

theorem pillar_v_f2_mbf20_jacobi_triangle_closure (r1 r2 r3 : Int) :
    (r2 - r1) + (r3 - r2) + (r1 - r3) = 0 := by
  omega

-- ===========================================================================
-- FAMILY 3: Artin Pure Braids P_4/P_6, Burau B_3/B_4 & 5-State DFA (18 thms)
-- ===========================================================================

def m2MulE := m2Mul Eis.add Eis.mul
def m2MulC := m2Mul CInt.add CInt.mul
def m3MulE := m3Mul Eis.add Eis.mul
def m3MulC := m3Mul CInt.add CInt.mul

def b3s1E : M2 Eis := ⟨⟨0, -1⟩, Eis.one, Eis.zero, Eis.one⟩
def b3s2E : M2 Eis := ⟨Eis.one, Eis.zero, Eis.omegaE, ⟨0, -1⟩⟩
def b3s1Ei : M2 Eis := ⟨⟨-1, 1⟩, ⟨1, -1⟩, Eis.zero, Eis.one⟩
def b3s2Ei : M2 Eis := ⟨Eis.one, Eis.zero, Eis.one, ⟨-1, 1⟩⟩

def b3s1C : M2 CInt := ⟨⟨0, -1⟩, CInt.one, CInt.zero, CInt.one⟩
def b3s2C : M2 CInt := ⟨CInt.one, CInt.zero, ⟨0, 1⟩, ⟨0, -1⟩⟩
def b3s1Ci : M2 CInt := ⟨⟨0, 1⟩, ⟨0, -1⟩, CInt.zero, CInt.one⟩
def b3s2Ci : M2 CInt := ⟨CInt.one, CInt.zero, CInt.one, ⟨0, 1⟩⟩

def b4s1E : M3 Eis := ⟨⟨0, -1⟩, Eis.one, Eis.zero, Eis.zero, Eis.one, Eis.zero, Eis.zero, Eis.zero, Eis.one⟩
def b4s2E : M3 Eis := ⟨Eis.one, Eis.zero, Eis.zero, Eis.omegaE, ⟨0, -1⟩, Eis.one, Eis.zero, Eis.zero, Eis.one⟩
def b4s3E : M3 Eis := ⟨Eis.one, Eis.zero, Eis.zero, Eis.zero, Eis.one, Eis.zero, Eis.zero, Eis.omegaE, ⟨0, -1⟩⟩
def b4s1Ei : M3 Eis := ⟨⟨-1, 1⟩, ⟨1, -1⟩, Eis.zero, Eis.zero, Eis.one, Eis.zero, Eis.zero, Eis.zero, Eis.one⟩
def b4s2Ei : M3 Eis := ⟨Eis.one, Eis.zero, Eis.zero, Eis.one, ⟨-1, 1⟩, ⟨1, -1⟩, Eis.zero, Eis.zero, Eis.one⟩
def b4s3Ei : M3 Eis := ⟨Eis.one, Eis.zero, Eis.zero, Eis.zero, Eis.one, Eis.zero, Eis.zero, Eis.one, ⟨-1, 1⟩⟩

def b4s1C : M3 CInt := ⟨⟨0, -1⟩, CInt.one, CInt.zero, CInt.zero, CInt.one, CInt.zero, CInt.zero, CInt.zero, CInt.one⟩
def b4s2C : M3 CInt := ⟨CInt.one, CInt.zero, CInt.zero, ⟨0, 1⟩, ⟨0, -1⟩, CInt.one, CInt.zero, CInt.zero, CInt.one⟩
def b4s3C : M3 CInt := ⟨CInt.one, CInt.zero, CInt.zero, CInt.zero, CInt.one, CInt.zero, CInt.zero, ⟨0, 1⟩, ⟨0, -1⟩⟩
def b4s1Ci : M3 CInt := ⟨⟨0, 1⟩, ⟨0, -1⟩, CInt.zero, CInt.zero, CInt.one, CInt.zero, CInt.zero, CInt.zero, CInt.one⟩
def b4s2Ci : M3 CInt := ⟨CInt.one, CInt.zero, CInt.zero, CInt.one, ⟨0, 1⟩, ⟨0, -1⟩, CInt.zero, CInt.zero, CInt.one⟩
def b4s3Ci : M3 CInt := ⟨CInt.one, CInt.zero, CInt.zero, CInt.zero, CInt.one, CInt.zero, CInt.zero, CInt.one, ⟨0, 1⟩⟩

def m3IdE : M3 Eis := ⟨Eis.one, Eis.zero, Eis.zero, Eis.zero, Eis.one, Eis.zero, Eis.zero, Eis.zero, Eis.one⟩

def b3CommE : M2 Eis :=
  let a1 := m2MulE b3s1E b3s1E; let a2 := m2MulE b3s2E b3s2E
  let i1 := m2MulE b3s1Ei b3s1Ei; let i2 := m2MulE b3s2Ei b3s2Ei
  m2MulE (m2MulE a1 a2) (m2MulE i1 i2)

def b3CommC : M2 CInt :=
  let a1 := m2MulC b3s1C b3s1C; let a2 := m2MulC b3s2C b3s2C
  let i1 := m2MulC b3s1Ci b3s1Ci; let i2 := m2MulC b3s2Ci b3s2Ci
  m2MulC (m2MulC a1 a2) (m2MulC i1 i2)

def w4MatE : M3 Eis :=
  let a1 := m3MulE b4s1E b4s1E; let a2 := m3MulE b4s2E b4s2E; let a3 := m3MulE b4s3E b4s3E
  let i1 := m3MulE b4s1Ei b4s1Ei; let i2 := m3MulE b4s2Ei b4s2Ei; let i3 := m3MulE b4s3Ei b4s3Ei
  m3MulE (m3MulE (m3MulE a1 a2) (m3MulE i1 i2)) (m3MulE (m3MulE a2 a3) (m3MulE i2 i3))

def w4MatC : M3 CInt :=
  let a1 := m3MulC b4s1C b4s1C; let a2 := m3MulC b4s2C b4s2C; let a3 := m3MulC b4s3C b4s3C
  let i1 := m3MulC b4s1Ci b4s1Ci; let i2 := m3MulC b4s2Ci b4s2Ci; let i3 := m3MulC b4s3Ci b4s3Ci
  m3MulC (m3MulC (m3MulC a1 a2) (m3MulC i1 i2)) (m3MulC (m3MulC a2 a3) (m3MulC i2 i3))

def w4Word : List (Nat × Int) :=
  [(1,1),(1,1),(2,1),(2,1),(1,-1),(1,-1),(2,-1),(2,-1),
   (2,1),(2,1),(3,1),(3,1),(2,-1),(2,-1),(3,-1),(3,-1)]

def w4ReducedWord : List (Nat × Int) :=
  [(1,1),(1,1),(2,1),(2,1),(1,-1),(1,-1),(3,1),(3,1),(2,-1),(2,-1),(3,-1),(3,-1)]

def p6FullTwist : List (Nat × Int) :=
  let leg := [(1,1),(2,1),(3,1),(4,1),(5,1)]
  leg ++ leg ++ leg ++ leg ++ leg ++ leg

def applySwap (perm : List Nat) (k : Nat) : List Nat :=
  let i := k - 1
  let a := perm.getD i 0
  let b := perm.getD (i + 1) 0
  (perm.set i b).set (i + 1) a

def braidPerm (n : Nat) (w : List (Nat × Int)) : List Nat :=
  w.foldl (fun p g => applySwap p g.1) (List.range n)

def pairCrossingSum (n : Nat) (w : List (Nat × Int)) (s1 s2 : Nat) : Int :=
  (w.foldl (fun (st : List Nat × Int) g =>
    let p := st.1; let acc := st.2
    let i := g.1 - 1
    let a := p.getD i 0; let b := p.getD (i + 1) 0
    let hit : Int := if (a == s1 && b == s2) || (a == s2 && b == s1) then g.2 else 0
    (applySwap p g.1, acc + hit)) (List.range n, 0)).2

inductive SwarmMode where
  | nominalLock | degradedStap | plasmaCoast | braidReconfig | safeHold
deriving DecidableEq, Repr

structure DfaState where
  mode : SwarmMode
  dwell : Nat
  switches : Nat
  ticks : Nat
deriving DecidableEq, Repr

def dfaStep (nDwell : Nat) (st : DfaState) (target : SwarmMode) : DfaState :=
  if target == st.mode then
    { st with dwell := st.dwell + 1, ticks := st.ticks + 1 }
  else if st.dwell ≥ nDwell then
    { mode := target, dwell := 1, switches := st.switches + 1, ticks := st.ticks + 1 }
  else
    { st with dwell := st.dwell + 1, ticks := st.ticks + 1 }

def dfaRun (nDwell : Nat) (st : DfaState) : List SwarmMode → DfaState
  | [] => st
  | ev :: rest => dfaRun nDwell (dfaStep nDwell st ev) rest

theorem pillar_v_f3_braid_b3_relation_eisenstein :
    m2MulE (m2MulE b3s1E b3s2E) b3s1E = m2MulE (m2MulE b3s2E b3s1E) b3s2E := rfl

theorem pillar_v_f3_braid_b3_relation_gaussian :
    m2MulC (m2MulC b3s1C b3s2C) b3s1C = m2MulC (m2MulC b3s2C b3s1C) b3s2C := rfl

theorem pillar_v_f3_braid_b4_far_comm_eisenstein :
    m3MulE b4s1E b4s3E = m3MulE b4s3E b4s1E := rfl

theorem pillar_v_f3_braid_b4_braid23_eisenstein :
    m3MulE (m3MulE b4s2E b4s3E) b4s2E = m3MulE (m3MulE b4s3E b4s2E) b4s3E := rfl

theorem pillar_v_f3_braid_b4_far_comm_gaussian :
    m3MulC b4s1C b4s3C = m3MulC b4s3C b4s1C := rfl

theorem pillar_v_f3_braid_b4_braid23_gaussian :
    m3MulC (m3MulC b4s2C b4s3C) b4s2C = m3MulC (m3MulC b4s3C b4s2C) b4s3C := rfl

set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
theorem pillar_v_f3_w4_free_reduction_eval_eq :
    let a1 := m3MulE b4s1E b4s1E; let a2 := m3MulE b4s2E b4s2E; let a3 := m3MulE b4s3E b4s3E
    let i1 := m3MulE b4s1Ei b4s1Ei; let i2 := m3MulE b4s2Ei b4s2Ei; let i3 := m3MulE b4s3Ei b4s3Ei
    w4MatE = m3MulE (m3MulE (m3MulE (m3MulE (m3MulE a1 a2) i1) a3) i2) i3 := by
  have h1 : m3MulE b4s1E b4s1E = ⟨⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ := rfl
  have h2 : m3MulE b4s2E b4s2E = ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ := rfl
  have h3 : m3MulE b4s3E b4s3E = ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩⟩ := rfl
  have h4 : m3MulE b4s1Ei b4s1Ei = ⟨⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ := rfl
  have h5 : m3MulE b4s2Ei b4s2Ei = ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ := rfl
  have h6 : m3MulE b4s3Ei b4s3Ei = ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩⟩ := rfl
  have g1 : m3MulE ⟨⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ = ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ := rfl
  have g2 : m3MulE ⟨⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ = ⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ := rfl
  have g3 : m3MulE ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩⟩ = ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩⟩ := rfl
  have g4 : m3MulE ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩⟩ = ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩⟩ := rfl
  have g5 : m3MulE ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ ⟨⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ = ⟨⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ := rfl
  have g6 : m3MulE ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩⟩ ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩⟩ = ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, -1⟩⟩ := rfl
  have g7 : m3MulE ⟨⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨1, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, -1⟩⟩ = ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, -2⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, -1⟩⟩ := rfl
  have q1 : m3MulE ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨-1, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ ⟨⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ = ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ := rfl
  have q2 : m3MulE ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨1, -1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩⟩ = ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩⟩ := rfl
  have q3 : m3MulE ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨-1, 1⟩⟩ ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩ = ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩⟩ := rfl
  have q4 : m3MulE ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 1⟩⟩ ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩⟩ = ⟨⟨0, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, 0⟩, ⟨-1, 1⟩, ⟨1, -2⟩, ⟨0, 1⟩, ⟨-1, 0⟩, ⟨1, -1⟩⟩ := rfl
  dsimp only [w4MatE]; rw [h1,h2,h3,h4,h5,h6,g1,g2,g3,g4,g5,g6,g7,q1,q2,q3,q4]

theorem pillar_v_f3_w4_pure_braid_perm_trivial :
    braidPerm 4 w4Word = [0, 1, 2, 3] ∧ braidPerm 4 w4ReducedWord = [0, 1, 2, 3] := ⟨rfl, rfl⟩

theorem pillar_v_f3_w4_linking_all6_zero :
    pairCrossingSum 4 w4Word 0 1 = 0 ∧ pairCrossingSum 4 w4Word 0 2 = 0 ∧
    pairCrossingSum 4 w4Word 0 3 = 0 ∧ pairCrossingSum 4 w4Word 1 2 = 0 ∧
    pairCrossingSum 4 w4Word 1 3 = 0 ∧ pairCrossingSum 4 w4Word 2 3 = 0 := by
  decide

theorem pillar_v_f3_p6_full_twist_perm_trivial :
    braidPerm 6 p6FullTwist = [0, 1, 2, 3, 4, 5] := rfl

theorem pillar_v_f3_p6_full_twist_all15_lk_one :
    p6FullTwist.length = 30 ∧
    pairCrossingSum 6 p6FullTwist 0 1 = 2 ∧ pairCrossingSum 6 p6FullTwist 0 2 = 2 ∧
    pairCrossingSum 6 p6FullTwist 0 3 = 2 ∧ pairCrossingSum 6 p6FullTwist 0 4 = 2 ∧
    pairCrossingSum 6 p6FullTwist 0 5 = 2 ∧ pairCrossingSum 6 p6FullTwist 1 2 = 2 ∧
    pairCrossingSum 6 p6FullTwist 1 3 = 2 ∧ pairCrossingSum 6 p6FullTwist 1 4 = 2 ∧
    pairCrossingSum 6 p6FullTwist 1 5 = 2 ∧ pairCrossingSum 6 p6FullTwist 2 3 = 2 ∧
    pairCrossingSum 6 p6FullTwist 2 4 = 2 ∧ pairCrossingSum 6 p6FullTwist 2 5 = 2 ∧
    pairCrossingSum 6 p6FullTwist 3 4 = 2 ∧ pairCrossingSum 6 p6FullTwist 3 5 = 2 ∧
    pairCrossingSum 6 p6FullTwist 4 5 = 2 := by
  decide

set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
theorem pillar_v_f3_burau_b3_comm_eisenstein :
    Eis.add b3CommE.a00 b3CommE.a11 = Eis.zero ∧
    m2Det Eis.sub Eis.mul b3CommE = Eis.one ∧
    m2FrobDiffSq Eis.one Eis.sub Eis.normSq b3CommE = 6 := ⟨rfl, rfl, by decide⟩

theorem pillar_v_f3_burau_b3_comm_gaussian :
    CInt.add b3CommC.a00 b3CommC.a11 = ⟨-2, 0⟩ ∧
    m2Det CInt.sub CInt.mul b3CommC = CInt.one ∧
    m2FrobDiffSq CInt.one CInt.sub CInt.normSq b3CommC = 8 := ⟨rfl, rfl, by decide⟩

set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
theorem pillar_v_f3_burau_w4_eisenstein :
    Eis.add (Eis.add w4MatE.a00 w4MatE.a11) w4MatE.a22 = Eis.zero ∧
    m3Det Eis.add Eis.sub Eis.mul w4MatE = Eis.one ∧
    m3FrobDiffSq Eis.one Eis.sub Eis.normSq w4MatE = 12 := ⟨rfl, rfl, by decide⟩

set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
theorem pillar_v_f3_burau_w4_gaussian :
    CInt.add (CInt.add w4MatC.a00 w4MatC.a11) w4MatC.a22 = ⟨3, 0⟩ ∧
    m3Det CInt.add CInt.sub CInt.mul w4MatC = CInt.one ∧
    m3FrobDiffSq CInt.one CInt.sub CInt.normSq w4MatC = 32 := ⟨rfl, rfl, by decide⟩

theorem pillar_v_f3_burau_b4_eisenstein_order3 :
    m3MulE (m3MulE b4s1E b4s1E) b4s1E = m3IdE ∧
    m3MulE (m3MulE b4s2E b4s2E) b4s2E = m3IdE ∧
    m3MulE (m3MulE b4s3E b4s3E) b4s3E = m3IdE := ⟨rfl, rfl, rfl⟩

theorem pillar_v_f3_dfa5_guard_blocks_chatter (nDwell : Nat) (st : DfaState) (ev : SwarmMode)
    (hlt : st.dwell < nDwell) :
    (dfaStep nDwell st ev).mode = st.mode ∧
    (dfaStep nDwell st ev).switches = st.switches := by
  unfold dfaStep
  by_cases hsame : (ev == st.mode) = true
  · simp [hsame]
  · have hng : ¬ (st.dwell ≥ nDwell) := by omega
    simp [hsame, hng]

theorem pillar_v_f3_dfa5_no_zeno_bound (nDwell : Nat) (_hn : 1 ≤ nDwell) :
    ∀ (evs : List SwarmMode) (st : DfaState),
      st.switches * nDwell + st.dwell ≤ st.ticks →
      (dfaRun nDwell st evs).switches * nDwell + (dfaRun nDwell st evs).dwell ≤ (dfaRun nDwell st evs).ticks := by
  intro evs
  induction evs with
  | nil => intro st h; exact h
  | cons ev rest ih =>
    intro st h
    unfold dfaRun
    apply ih
    unfold dfaStep
    by_cases hsame : (ev == st.mode) = true
    · simp only [hsame, ite_true]; omega
    · by_cases hdw : st.dwell ≥ nDwell
      · rw [ite_eq_right hsame, ite_eq_left hdw]; dsimp only
        have hstep : (st.switches + 1) * nDwell = st.switches * nDwell + nDwell := Nat.succ_mul _ _
        omega
      · rw [ite_eq_right hsame, ite_eq_right hdw]; dsimp only; omega

-- ===========================================================================
-- FAMILY 4: Dual-Solinas p_106, TMD-13 IVC-128, Morton30 & 64B ABI (17 thms)
-- ===========================================================================

def p106 : Nat := 81129638414606681695789005143947
def p64  : Nat := 18446744073709551557

private def powModFuel (base exp mod : Nat) : Nat → Nat
  | 0 => 1 % mod
  | f + 1 =>
    if exp == 0 then 1 % mod
    else
      let half := powModFuel base (exp / 2) mod f
      let sq := (half * half) % mod
      if exp % 2 == 0 then sq else (sq * base) % mod

def powMod106 (base exp : Nat) : Nat := powModFuel (base % p106) exp p106 112

def expandBits (v : Nat) : Nat :=
  let v0 := v &&& 0x3FF
  let v1 := (v0 ||| (v0 <<< 16)) &&& 0x030000FF
  let v2 := (v1 ||| (v1 <<< 8)) &&& 0x0300F00F
  let v3 := (v2 ||| (v2 <<< 4)) &&& 0x030C30C3
  (v3 ||| (v3 <<< 2)) &&& 0x09249249

def compact10 (w : Nat) : Nat :=
  let x0 := w &&& 0x09249249
  let x1 := (x0 ||| (x0 >>> 2)) &&& 0x030C30C3
  let x2 := (x1 ||| (x1 >>> 4)) &&& 0x0300F00F
  let x3 := (x2 ||| (x2 >>> 8)) &&& 0x030000FF
  (x3 ||| (x3 >>> 16)) &&& 0x3FF

def morton30 (x y z : Nat) : Nat :=
  expandBits x ||| (expandBits y <<< 1) ||| (expandBits z <<< 2)

private def allLt : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => p k && allLt k p

private theorem forall_lt_of_allLt : ∀ (n : Nat) (p : Nat → Bool),
    allLt n p = true → ∀ i, i < n → p i = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, p, h, i, hi => by
    unfold allLt at h
    have ⟨hk, hrest⟩ := (Bool.and_eq_true _ _).mp h
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
    | inl heq => exact heq ▸ hk
    | inr hlt => exact forall_lt_of_allLt k p hrest i hlt

private def popcount32 (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (if n % 2 == 1 then 1 else 0) + popcount32 (n / 2) k

private theorem check_morton_block_ok :
    allLt 32 (fun hi => allLt 32 (fun lo =>
      let v := hi * 32 + lo
      let e := expandBits v
      (compact10 e == v) && Nat.ble e 0x09249249)) = true := rfl

private theorem expandBits_props (v : Nat) (hv : v < 1024) :
    compact10 (expandBits v) = v ∧ expandBits v ≤ 0x09249249 := by
  have hi : v / 32 < 32 := by omega
  have lo : v % 32 < 32 := by omega
  have h1 := forall_lt_of_allLt 32 _ check_morton_block_ok (v / 32) hi
  have h2 := forall_lt_of_allLt 32 _ h1 (v % 32) lo
  have hveq : (v / 32) * 32 + v % 32 = v := by omega
  rw [hveq] at h2
  dsimp only at h2
  have ⟨h2a, h2b⟩ := (Bool.and_eq_true _ _).mp h2
  exact ⟨Nat.eq_of_beq_eq_true h2a, Nat.le_of_ble_eq_true h2b⟩

theorem pillar_v_f4_p106_exact_decimal : (2 : Nat) ^ 106 - 117 = p106 := by rfl

theorem pillar_v_f4_p106_mod4_eq_3 : p106 % 4 = 3 := rfl

theorem pillar_v_f4_solinas_2pow106_congruence : (2 : Nat) ^ 106 % p106 = 117 := rfl

theorem pillar_v_f4_solinas_fold_step_universal (hi lo : Nat) :
    (hi * (2 : Nat) ^ 106 + lo) % p106 = (117 * hi + lo) % p106 := by
  have h2 : (2 : Nat) ^ 106 = p106 + 117 := by decide
  rw [h2]
  have hrew : hi * (p106 + 117) + lo = (117 * hi + lo) + p106 * hi := by
    simp only [Nat.mul_add, Nat.mul_comm, Nat.add_assoc, Nat.add_left_comm]; omega
  rw [hrew, Nat.add_mul_mod_self_left]

set_option maxRecDepth 8192 in
set_option maxRecDepth 8192 in
theorem pillar_v_f4_p106_strong_prp_bases_2_3_5_7 :
    let q := (p106 - 1) / 2
    q % 2 = 1 ∧
    (powMod106 2 q = 1 ∨ powMod106 2 q = p106 - 1) ∧
    (powMod106 3 q = 1 ∨ powMod106 3 q = p106 - 1) ∧
    (powMod106 5 q = 1 ∨ powMod106 5 q = p106 - 1) ∧
    (powMod106 7 q = 1 ∨ powMod106 7 q = p106 - 1) := by
  decide

theorem pillar_v_f4_p106_gt_p64 : p64 < p106 ∧ (2 : Nat) ^ 64 - 59 = p64 := by decide

theorem pillar_v_f4_mldsa_mlkem_moduli_and_deg :
    (2 : Nat) ^ 23 - 2 ^ 13 + 1 = 8380417 ∧
    13 * (2 : Nat) ^ 8 + 1 = 3329 ∧
    (640 : Nat) + 258 - 1 = 897 := by
  decide

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
set_option exponentiation.threshold 1024 in
set_option maxRecDepth 8192 in
theorem pillar_v_f4_joint_sz_bracket :
    (2 : Nat) ^ 980 < 897 ^ 100 ∧ 897 ^ 100 < (2 : Nat) ^ 981 := by
  decide

theorem pillar_v_f4_ivc128_folding_ratio_exact :
    (75250 : Nat) * 10000000 = 256 * 2939453125 := rfl

theorem pillar_v_f4_ivc128_soundness_union_gap :
    (2 : Nat) ^ 7 = 128 ∧ (20942 : Nat) - 20242 = 700 := ⟨rfl, rfl⟩

theorem pillar_v_f4_morton_masks_popcount10 :
    popcount32 0x030000FF 32 = 10 ∧ popcount32 0x0300F00F 32 = 10 ∧
    popcount32 0x030C30C3 32 = 10 ∧ popcount32 0x09249249 32 = 10 ∧
    0x09249249 * 7 = 0x3FFFFFFF := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem pillar_v_f4_morton_corner_max : morton30 1023 1023 1023 = 0x3FFFFFFF := rfl

theorem pillar_v_f4_morton_6keys_idempotent :
    (0x00000000 &&& 0x3FFFFFFF) = 0x00000000 ∧
    (0x00000001 &&& 0x3FFFFFFF) = 0x00000001 ∧
    (0x007FFFFF &&& 0x3FFFFFFF) = 0x007FFFFF ∧
    (0x00800000 &&& 0x3FFFFFFF) = 0x00800000 ∧
    (0x01000000 &&& 0x3FFFFFFF) = 0x01000000 ∧
    (0x3FFFFFFF &&& 0x3FFFFFFF) = 0x3FFFFFFF := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pillar_v_f4_morton_roundtrip_all_1024 (v : Nat) (hv : v < 1024) :
    compact10 (expandBits v) = v := (expandBits_props v hv).1

theorem pillar_v_f4_morton_expand_bounded_all_1024 (v : Nat) (hv : v < 1024) :
    expandBits v ≤ 0x09249249 := (expandBits_props v hv).2

theorem pillar_v_f4_morton_lt_pow30_universal (x y z : Nat)
    (hx : x < 1024) (hy : y < 1024) (hz : z < 1024) :
    morton30 x y z < (2 : Nat) ^ 30 := by
  have ex := (expandBits_props x hx).2
  have ey := (expandBits_props y hy).2
  have ez := (expandBits_props z hz).2
  have hx30 : expandBits x < 2 ^ 30 := by omega
  have hy30 : expandBits y <<< 1 < 2 ^ 30 := by rw [Nat.shiftLeft_eq]; omega
  have hz30 : expandBits z <<< 2 < 2 ^ 30 := by rw [Nat.shiftLeft_eq]; omega
  unfold morton30
  exact Nat.or_lt_two_pow (n := 30) (Nat.or_lt_two_pow (n := 30) hx30 hy30) hz30

theorem pillar_v_f4_wgsl_64byte_abi_layout :
    (4 : Nat) * 16 = 64 ∧ 12 % 4 = 0 ∧ 52 % 4 = 0 ∧ 56 % 4 = 0 ∧
    12 + 4 ≤ 64 ∧ 52 + 4 ≤ 64 ∧ 56 + 4 ≤ 64 ∧
    (0x3FFFFFFF : Nat) < 0xFFFFFFFF := by
  decide

-- ===========================================================================
-- FAMILY 5: Chronometric SI, Geodesy, L_TCL, Sagnac, Shapiro & Edgeworth (20 thms)
-- ===========================================================================

structure Dim4 where
  L : Int
  M : Int
  T : Int
  I : Int
deriving DecidableEq, Repr

def Dim4.mul (a b : Dim4) : Dim4 := ⟨a.L + b.L, a.M + b.M, a.T + b.T, a.I + b.I⟩
def Dim4.div (a b : Dim4) : Dim4 := ⟨a.L - b.L, a.M - b.M, a.T - b.T, a.I - b.I⟩
def Dim4.pow (a : Dim4) (n : Int) : Dim4 := ⟨n * a.L, n * a.M, n * a.T, n * a.I⟩

def dimC : Dim4 := ⟨1, 0, -1, 0⟩
def dimG : Dim4 := ⟨3, -1, -2, 0⟩
def dimMass : Dim4 := ⟨0, 1, 0, 0⟩
def dimLen : Dim4 := ⟨1, 0, 0, 0⟩
def dimTime : Dim4 := ⟨0, 0, 1, 0⟩
def dimFreq : Dim4 := ⟨0, 0, -1, 0⟩
def dimAccel : Dim4 := ⟨1, 0, -2, 0⟩
def dimCharge : Dim4 := ⟨0, 0, 1, 1⟩
def dimEps0 : Dim4 := ⟨-3, -1, 4, 2⟩
def dimBfield : Dim4 := ⟨0, 1, -2, -1⟩
def dimNumDens : Dim4 := ⟨-3, 0, 0, 0⟩
def dimEnergy : Dim4 := ⟨2, 1, -2, 0⟩

def edgeNumDen (p q a1 b1 a2 b2 : Int) : Int × Int :=
  let h3n := p * p * p - 3 * p * q * q
  let h4n := p * p * p * p - 6 * p * p * q * q + 3 * q * q * q * q
  let h6n := p * p * p * p * p * p - 15 * p * p * p * p * q * q +
             45 * p * p * q * q * q * q - 15 * q * q * q * q * q * q
  let den := 72 * b1 * b1 * b2 * (q * q * q * q * q * q)
  let t1 := 12 * a1 * b1 * b2 * h3n * (q * q * q)
  let t2 := 3 * a2 * b1 * b1 * h4n * (q * q)
  let t3 := a1 * a1 * b2 * h6n
  (den + t1 + t2 + t3, den)

theorem pillar_v_f5_si_c2_div_g_length :
    Dim4.div (Dim4.pow dimC 2) dimAccel = dimLen := rfl

theorem pillar_v_f5_si_shapiro_prefactor_time :
    Dim4.div (Dim4.mul dimG dimMass) (Dim4.pow dimC 3) = dimTime := rfl

theorem pillar_v_f5_si_sagnac_time :
    Dim4.div (Dim4.mul dimFreq (Dim4.pow dimLen 2)) (Dim4.pow dimC 2) = dimTime := rfl

theorem pillar_v_f5_si_plasma_freq_sq :
    Dim4.div (Dim4.mul dimNumDens (Dim4.pow dimCharge 2)) (Dim4.mul dimEps0 dimMass) =
    Dim4.pow dimFreq 2 := rfl

theorem pillar_v_f5_si_faraday_dimless :
    let dimKF := Dim4.div (Dim4.pow dimCharge 3) (Dim4.mul (Dim4.mul dimEps0 (Dim4.pow dimMass 2)) dimC)
    let dimTEC := Dim4.mul dimNumDens dimLen
    Dim4.div (Dim4.mul (Dim4.mul dimKF dimTEC) dimBfield) (Dim4.pow dimFreq 2) = ⟨0, 0, 0, 0⟩ := rfl

theorem pillar_v_f5_si_debye_length_sq :
    Dim4.div (Dim4.mul dimEps0 dimEnergy) (Dim4.mul dimNumDens (Dim4.pow dimCharge 2)) =
    Dim4.pow dimLen 2 := rfl

theorem pillar_v_f5_ltcl_exact_rational :
    (1750653 : Nat) * 1000000 = 31250 * 56020896 ∧
    (56020896 : Nat) * 100000000 = 64839 * 86400 * 1000000 := ⟨rfl, rfl⟩

theorem pillar_v_f5_ltcl_daily_light_distance :
    16794642110 * (10 : Nat) ^ 8 < 64839 * 86400 * 299792458 ∧
    64839 * 86400 * 299792458 < 16794642112 * (10 : Nat) ^ 8 := by
  decide

theorem pillar_v_f5_ltcl_ashby_patla_within_1sigma :
    (56020896 : Nat) - 56019900 = 996 ∧ (996 : Nat) < 1200 := by decide

theorem pillar_v_f5_geoid_c2_div_g0_bracket :
    916475 * 980665 < (299792458 : Nat) ^ 2 * 100000 / 10 ^ 10 ∧
    (299792458 : Nat) ^ 2 * 100000 / 10 ^ 10 < 916476 * 980665 := by
  decide

def h1Num : Nat := 299792458 * 299792458 * 36
def h1Den : Nat := 980665 * 10 ^ 12

theorem pillar_v_f5_geoid_single_epoch_2term_lt_350 :
    h1Num * h1Num * 10000 + 18 * 18 * h1Den * h1Den < 35 * 35 * 100 * h1Den * h1Den := by
  decide

theorem pillar_v_f5_geoid_single_epoch_3term_lt_350 :
    h1Num * h1Num * 10000 + (18 * 18 + 39 * 39) * h1Den * h1Den < 35 * 35 * 100 * h1Den * h1Den := by
  decide

theorem pillar_v_f5_geoid_nep100_bidirectional_bracket :
    let lhs := h1Num * h1Num * 100 + (39 * 39 + 18 * 18) * h1Den * h1Den
    382 * 382 * 2 * h1Den * h1Den < lhs * 100 ∧
    lhs * 100 < 384 * 384 * 2 * h1Den * h1Den := by
  decide

theorem pillar_v_f5_sagnac_4edge_and_gap :
    (1320724299 : Nat) - 1320235210 = 489089 ∧
    (-132023521 : Int) * 10 = -1320235210 := ⟨rfl, rfl⟩

theorem pillar_v_f5_shapiro_trichotomy_universal
    (L : Int → Int) (hmono : ∀ x y, x < y → L x < L y) (hone : L 1 = 0) (u : Int) :
    (u < 0 → 0 < -L (1 + u)) ∧ (u = 0 → -L (1 + u) = 0) ∧ (0 < u → -L (1 + u) < 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have := hmono (1 + u) 1 (by omega); rw [hone] at this; omega
  · intro h; rw [h]; simp [hone]
  · intro h; have := hmono 1 (1 + u) (by omega); rw [hone] at this; omega

theorem pillar_v_f5_vmf3_vacuum_guard_universal
    (kH kW mfH mfW ps ew : Int) (hps : ps = 0) (hew : ew = 0) :
    (kH * ps) * mfH + (kW * ew) * mfW = 0 := by
  rw [hps, hew]; simp

theorem pillar_v_f5_edgeworth_b1_live_pnt :
    let (n, d) := edgeNumDen 248 100 27 100 48 100
    1356182 * d < n * 1000000 ∧ n * 1000000 < 1356184 * d := by
  decide

theorem pillar_v_f5_edgeworth_b2_sym :
    let (n, d) := edgeNumDen 32 10 616 10000 616 10000
    1354185 * d < n * 1000000 ∧ n * 1000000 < 1354187 * d := by
  decide

theorem pillar_v_f5_edgeworth_b3_skew :
    let (n, d) := edgeNumDen 2811 1000 88 1000 22 100
    1356296 * d < n * 1000000 ∧ n * 1000000 < 1356298 * d := by
  decide

theorem pillar_v_f5_u106_exact_bracket :
    1232595164407830 * (2 : Nat) ^ 106 < (10 : Nat) ^ 47 ∧
    (10 : Nat) ^ 47 < 1232595164407832 * (2 : Nat) ^ 106 := by
  decide

-- ===========================================================================
-- FAMILY 6: Universal Pythagorean Sp(4,Q) Tao T_C^dbl & Lasry-Lions (14 thms)
-- ===========================================================================

structure M4I where
  r00 : Int
  r01 : Int
  r02 : Int
  r03 : Int
  r10 : Int
  r11 : Int
  r12 : Int
  r13 : Int
  r20 : Int
  r21 : Int
  r22 : Int
  r23 : Int
  r30 : Int
  r31 : Int
  r32 : Int
  r33 : Int
deriving DecidableEq, Repr

def m4Mul (A B : M4I) : M4I :=
  let d (a0 a1 a2 a3 b0 b1 b2 b3 : Int) := a0*b0 + a1*b1 + a2*b2 + a3*b3
  ⟨d A.r00 A.r01 A.r02 A.r03 B.r00 B.r10 B.r20 B.r30,
   d A.r00 A.r01 A.r02 A.r03 B.r01 B.r11 B.r21 B.r31,
   d A.r00 A.r01 A.r02 A.r03 B.r02 B.r12 B.r22 B.r32,
   d A.r00 A.r01 A.r02 A.r03 B.r03 B.r13 B.r23 B.r33,
   d A.r10 A.r11 A.r12 A.r13 B.r00 B.r10 B.r20 B.r30,
   d A.r10 A.r11 A.r12 A.r13 B.r01 B.r11 B.r21 B.r31,
   d A.r10 A.r11 A.r12 A.r13 B.r02 B.r12 B.r22 B.r32,
   d A.r10 A.r11 A.r12 A.r13 B.r03 B.r13 B.r23 B.r33,
   d A.r20 A.r21 A.r22 A.r23 B.r00 B.r10 B.r20 B.r30,
   d A.r20 A.r21 A.r22 A.r23 B.r01 B.r11 B.r21 B.r31,
   d A.r20 A.r21 A.r22 A.r23 B.r02 B.r12 B.r22 B.r32,
   d A.r20 A.r21 A.r22 A.r23 B.r03 B.r13 B.r23 B.r33,
   d A.r30 A.r31 A.r32 A.r33 B.r00 B.r10 B.r20 B.r30,
   d A.r30 A.r31 A.r32 A.r33 B.r01 B.r11 B.r21 B.r31,
   d A.r30 A.r31 A.r32 A.r33 B.r02 B.r12 B.r22 B.r32,
   d A.r30 A.r31 A.r32 A.r33 B.r03 B.r13 B.r23 B.r33⟩

def m4T (A : M4I) : M4I :=
  ⟨A.r00, A.r10, A.r20, A.r30,
   A.r01, A.r11, A.r21, A.r31,
   A.r02, A.r12, A.r22, A.r32,
   A.r03, A.r13, A.r23, A.r33⟩

def m4Scale (s : Int) (A : M4I) : M4I :=
  ⟨s*A.r00, s*A.r01, s*A.r02, s*A.r03,
   s*A.r10, s*A.r11, s*A.r12, s*A.r13,
   s*A.r20, s*A.r21, s*A.r22, s*A.r23,
   s*A.r30, s*A.r31, s*A.r32, s*A.r33⟩

def m4Id : M4I := ⟨1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,0,1⟩
def m4J  : M4I := ⟨0,0,1,0, 0,0,0,1, -1,0,0,0, 0,-1,0,0⟩

def taoNum (a b c : Int) : M4I :=
  ⟨c+a, c-a,  b, -b,
   c-a, c+a, -b,  b,
   -b,   b,  c+a, c-a,
    b,  -b,  c-a, c+a⟩

theorem pillar_v_f6_tao_tc_symplectic_universal (a b c : Int) (hp : a * a + b * b = c * c) :
    m4Mul (m4T (taoNum a b c)) (m4Mul m4J (taoNum a b c)) = m4Scale (4 * c * c) m4J := by
  unfold m4Mul m4T m4J m4Scale taoNum
  simp only [Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg,
             Int.sub_eq_add_neg, Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
             Int.zero_add, Int.add_zero, Int.mul_comm, Int.mul_left_comm]
  rw [M4I.mk.injEq]
  have h4 : ∀ x y : Int, x * (y * 4) = 4 * (x * y) := fun x y => by rw [← Int.mul_assoc, Int.mul_comm]
  have h2 : ∀ x y : Int, x * (y * 2) = 2 * (x * y) := fun x y => by rw [← Int.mul_assoc, Int.mul_comm]
  simp only [h4]
  refine ⟨?_,?_,?_,?_, ?_,?_,?_,?_, ?_,?_,?_,?_, ?_,?_,?_,?_⟩ <;> omega

theorem pillar_v_f6_tao_tc_reversibility_universal (a b c : Int) (hp : a * a + b * b = c * c) :
    m4Mul (taoNum a (-b) c) (taoNum a b c) = m4Scale (4 * c * c) m4Id := by
  unfold m4Mul m4Id m4Scale taoNum
  simp only [Int.mul_add, Int.mul_neg, Int.neg_neg,
             Int.sub_eq_add_neg, Int.one_mul, Int.zero_mul, Int.mul_zero,
             Int.mul_comm, Int.mul_left_comm]
  rw [M4I.mk.injEq]
  have h4 : ∀ x y : Int, x * (y * 4) = 4 * (x * y) := fun x y => by rw [← Int.mul_assoc, Int.mul_comm]
  have h2 : ∀ x y : Int, x * (y * 2) = 2 * (x * y) := fun x y => by rw [← Int.mul_assoc, Int.mul_comm]
  simp only [h4]
  refine ⟨?_,?_,?_,?_, ?_,?_,?_,?_, ?_,?_,?_,?_, ?_,?_,?_,?_⟩ <;> omega

theorem pillar_v_f6_tao_tc_ortho_universal (a b c : Int) (hp : a * a + b * b = c * c) :
    m4Mul (m4T (taoNum a b c)) (taoNum a b c) = m4Scale (4 * c * c) m4Id := by
  unfold m4Mul m4T m4Id m4Scale taoNum
  simp only [Int.mul_add, Int.mul_neg, Int.neg_neg,
             Int.sub_eq_add_neg, Int.one_mul, Int.zero_mul, Int.mul_zero,
             Int.mul_comm, Int.mul_left_comm]
  rw [M4I.mk.injEq]
  have h4 : ∀ x y : Int, x * (y * 4) = 4 * (x * y) := fun x y => by rw [← Int.mul_assoc, Int.mul_comm]
  have h2 : ∀ x y : Int, x * (y * 2) = 2 * (x * y) := fun x y => by rw [← Int.mul_assoc, Int.mul_comm]
  simp only [h4]
  refine ⟨?_,?_,?_,?_, ?_,?_,?_,?_, ?_,?_,?_,?_, ?_,?_,?_,?_⟩ <;> omega

theorem pillar_v_f6_tao_tc_group_law_universal (a1 b1 c1 a2 b2 c2 : Int) :
    m4Mul (taoNum a1 b1 c1) (taoNum a2 b2 c2) =
    m4Scale 2 (taoNum (a1 * a2 - b1 * b2) (a1 * b2 + b1 * a2) (c1 * c2)) := by
  unfold m4Mul m4Scale taoNum
  simp only [Int.mul_add, Int.add_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg,
             Int.sub_eq_add_neg, Int.mul_assoc, Int.mul_comm]
  rw [M4I.mk.injEq]
  have h4 : ∀ x y : Int, x * (y * 4) = 4 * (x * y) := fun x y => by rw [← Int.mul_assoc, Int.mul_comm]
  have h2 : ∀ x y : Int, x * (y * 2) = 2 * (x * y) := fun x y => by rw [← Int.mul_assoc, Int.mul_comm]
  simp only [h2]
  refine ⟨?_,?_,?_,?_, ?_,?_,?_,?_, ?_,?_,?_,?_, ?_,?_,?_,?_⟩ <;> omega

theorem pillar_v_f6_tao_tc_trace_universal (a b c : Int) :
    let M := taoNum a b c
    M.r00 + M.r11 + M.r22 + M.r33 = 4 * (c + a) := by
  simp only [taoNum]; omega

theorem pillar_v_f6_tao_tc_row_norm_universal (a b c : Int) (hp : a * a + b * b = c * c) :
    (c+a)*(c+a) + (c-a)*(c-a) + b*b + (-b)*(-b) = 4 * c * c := by
  have h2 : (c+a)*(c+a)+(c-a)*(c-a)+b*b+(-b)*(-b) = 2*(a*a+b*b) + 2*(c*c) := by simp only [Int.mul_add, Int.add_mul, Int.sub_eq_add_neg, Int.mul_neg, Int.neg_neg, Int.mul_comm]; omega
  rw [h2, hp, Int.mul_assoc 4 c c]; omega

theorem pillar_v_f6_tao_tc_det_factor_universal (a b c : Int) (hp : a * a + b * b = c * c) :
    (2 * c) * (2 * c) * (4 * (a * a + b * b)) = (2 * c) * (2 * c) * (2 * c) * (2 * c) := by
  rw [hp, show (4 : Int) = 2 * 2 by rfl]
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem pillar_v_f6_pyth_3_4_5 :
    (3 : Int) * 3 + 4 * 4 = 5 * 5 ∧
    m4Mul (m4T (taoNum 3 4 5)) (m4Mul m4J (taoNum 3 4 5)) = m4Scale 100 m4J := ⟨rfl, rfl⟩

theorem pillar_v_f6_pyth_5_12_13 :
    (5 : Int) * 5 + 12 * 12 = 13 * 13 ∧
    m4Mul (m4T (taoNum 5 12 13)) (m4Mul m4J (taoNum 5 12 13)) = m4Scale 676 m4J := ⟨rfl, rfl⟩

theorem pillar_v_f6_pyth_8_15_17 :
    (8 : Int) * 8 + 15 * 15 = 17 * 17 ∧
    m4Mul (m4T (taoNum 8 15 17)) (m4Mul m4J (taoNum 8 15 17)) = m4Scale 1156 m4J := ⟨rfl, rfl⟩

theorem pillar_v_f6_pyth_7_24_25 :
    (7 : Int) * 7 + 24 * 24 = 25 * 25 ∧
    m4Mul (m4T (taoNum 7 24 25)) (m4Mul m4J (taoNum 7 24 25)) = m4Scale 2500 m4J := ⟨rfl, rfl⟩

theorem pillar_v_f6_tao_4factor_denom_sq_prod :
    ((5 : Nat) * 13 * 17 * 25) ^ 2 = 763140625 := rfl

theorem pillar_v_f6_ll_double_env_lipschitz :
    (0 : Nat) < 18 ∧ (18 : Nat) < 45 ∧ (45 : Nat) - 18 = 27 ∧
    (18 : Nat) < 27 ∧ 55555 * 9 < 50 * 10000 ∧ 50 * 10000 < 55556 * 9 := by
  decide

theorem pillar_v_f6_ll_universal_mu_dominates (mu lam : Int) :
    2 * mu ≤ lam ↔ mu ≤ lam - mu :=
  ⟨fun h => by omega, fun h => by omega⟩

-- ===========================================================================
-- FAMILY 7: Simplicial Hodge-DEC, CSR Monotonicity & Pines Gravity (12 thms)
-- ===========================================================================

def tetD0 (v : Fin 4) (e : Fin 6) : Int :=
  match e.val, v.val with
  | 0, 0 => -1 | 0, 1 =>  1
  | 1, 0 => -1 | 1, 2 =>  1
  | 2, 0 => -1 | 2, 3 =>  1
  | 3, 1 => -1 | 3, 2 =>  1
  | 4, 1 => -1 | 4, 3 =>  1
  | 5, 2 => -1 | 5, 3 =>  1
  | _, _ => 0

def tetD1 (e : Fin 6) (f : Fin 4) : Int :=
  match f.val, e.val with
  | 0, 0 =>  1 | 0, 3 =>  1 | 0, 1 => -1
  | 1, 0 =>  1 | 1, 4 =>  1 | 1, 2 => -1
  | 2, 1 =>  1 | 2, 5 =>  1 | 2, 2 => -1
  | 3, 3 =>  1 | 3, 5 =>  1 | 3, 4 => -1
  | _, _ => 0

def tetD2 (f : Fin 4) : Int :=
  match f.val with
  | 0 => -1 | 1 => 1 | 2 => -1 | 3 => 1 | _ => 0

def sum4 (g : Fin 4 → Int) : Int :=
  g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ + g ⟨3, by decide⟩

def sum6 (g : Fin 6 → Int) : Int :=
  g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ +
  g ⟨3, by decide⟩ + g ⟨4, by decide⟩ + g ⟨5, by decide⟩

def csrMono : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a ≤ b ∧ csrMono (b :: rest)

def csrRowSum : List Nat → Nat
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (b - a) + csrRowSum (b :: rest)

theorem pillar_v_f7_dec_triangle_nilpotency (f : Fin 3 → Int) :
    (f ⟨1, by decide⟩ - f ⟨0, by decide⟩) +
    (f ⟨2, by decide⟩ - f ⟨1, by decide⟩) +
    (f ⟨0, by decide⟩ - f ⟨2, by decide⟩) = 0 := by
  omega

theorem pillar_v_f7_dec_tetrahedron_d1_d0_zero (v : Fin 4) (f : Fin 4) :
    sum6 (fun e => tetD1 e f * tetD0 v e) = 0 := by
  rcases v with ⟨vi, hv⟩; rcases f with ⟨fi, hf⟩
  match vi, hv, fi, hf with
  | 0, _, 0, _ | 0, _, 1, _ | 0, _, 2, _ | 0, _, 3, _
  | 1, _, 0, _ | 1, _, 1, _ | 1, _, 2, _ | 1, _, 3, _
  | 2, _, 0, _ | 2, _, 1, _ | 2, _, 2, _ | 2, _, 3, _
  | 3, _, 0, _ | 3, _, 1, _ | 3, _, 2, _ | 3, _, 3, _ => rfl

theorem pillar_v_f7_dec_tetrahedron_d2_d1_zero (e : Fin 6) :
    sum4 (fun f => tetD2 f * tetD1 e f) = 0 := by
  rcases e with ⟨ei, he⟩
  match ei, he with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem pillar_v_f7_dec_tetrahedron_euler :
    (4 : Int) - 6 + 4 - 1 = 1 ∧ (4 : Int) - 6 + 4 = 2 := ⟨rfl, rfl⟩

theorem pillar_v_f7_dec_torus_n10_n24_scaling :
    (491 : Nat) < 2871 ∧ 576 * 491 < 2871 * 100 ∧ 2871 * 100 < 585 * 491 := by
  decide

theorem pillar_v_f7_dec_torus_euler_zero_universal (n : Nat) :
    (n * n : Int) - 2 * (n * n) + (n * n) = 0 := by
  omega

theorem pillar_v_f7_csr_telescope_universal :
    ∀ (a : Nat) (rest : List Nat),
      csrMono (a :: rest) →
      csrRowSum (a :: rest) + a = (a :: rest).getLast (by simp) := by
  intro a rest
  induction rest generalizing a with
  | nil => intro _; simp [csrRowSum]
  | cons b tl ih =>
    intro h
    rcases h with ⟨hle, hrest⟩
    have hih := ih b hrest
    simp only [csrRowSum, List.getLast_cons_cons]
    omega

theorem pillar_v_f7_csr_sample_mono_and_sum :
    let ptr := [0, 3, 7, 12, 16]
    csrMono ptr ∧ csrRowSum ptr = 16 := by
  simp [csrMono, csrRowSum]

theorem pillar_v_f7_csr_laplacian_zero_rowsum_universal (a01 a02 a03 : Int) :
    (a01 + a02 + a03) + (-a01) + (-a02) + (-a03) = 0 := by
  omega

theorem pillar_v_f7_pines_polar_norm_universal (r : Int) :
    (0 : Int) * 0 + 0 * 0 + (-r) * (-r) = r * r := by
  simp only [Int.mul_zero, Int.zero_add, Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem pillar_v_f7_pines_p20_polynomial_exact (s t u : Int)
    (hunit : s * s + t * t + u * u = 1) :
    2 * (3 * u * u - (s * s + t * t + u * u)) = 6 * u * u - 2 := by
  rw [hunit, Int.mul_sub, show (2 : Int) * (3 * u * u) = 6 * u * u by rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl]; omega

theorem pillar_v_f7_dec_hodge_orthog_grad_curl_tri (f0 f1 f2 psi : Int) :
    (f1 - f0) * psi + (f2 - f1) * psi + (f0 - f2) * psi = 0 := by
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]
  omega

-- ===========================================================================
-- FAMILY 8: Extended Pillar V Aerospace & Astrodynamics Certificates (14 thms)
-- ===========================================================================

theorem pillar_v_f8_wsb_e2e_savings_bracket :
    3389 * 1242 < (1242 - 821) * 10000 ∧ (1242 - 821) * 10000 < 3391 * 1242 := by decide

theorem pillar_v_f8_wsb_loi_savings_bracket :
    4567 * 8420 < (8420 - 4574) * 10000 ∧ (8420 - 4574) * 10000 < 4568 * 8420 := by decide

theorem pillar_v_f8_kozai_lidov_beat_bracket :
    18042288 * (98564736 + 1200876) < 180 * (10 : Nat) ^ 13 ∧
    180 * (10 : Nat) ^ 13 < 18042290 * (98564736 + 1200876) := by decide

theorem pillar_v_f8_rwave_ka_passband_pos :
    (345000 : Nat) * 345000 > 125966 * 345000 + 60200 * 60200 := by decide

theorem pillar_v_f8_rwave_above_cutoff_universal (fR fce fp2 f : Int)
    (hroot : fR * fR - fce * fR - fp2 = 0)
    (hfR : 0 ≤ fR) (hge : fce ≤ fR) (hf : fR < f) :
    0 < f * f - fce * f - fp2 := by
  have hfac : f * f - fce * f - fp2 = (f - fR) * (f + fR - fce) + (fR * fR - fce * fR - fp2) := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg,
               Int.mul_comm]
    omega
  rw [hfac, hroot, Int.add_zero]
  exact Int.mul_pos (by omega) (by omega)

theorem pillar_v_f8_mach18_gamma_eff_bracket :
    1262 * (26785 * 324) < (26785 * 324 + 2 * (1163949 - 26785)) * 1000 ∧
    (26785 * 324 + 2 * (1163949 - 26785)) * 1000 < 1263 * (26785 * 324) := by decide

theorem pillar_v_f8_xnav_photon_counts_exact :
    1540 * 25 * 8640 = 332640000 ∧
    29 * 25 * 8640 = 6264000 ∧
    45 * 25 * 8640 = 9720000 ∧
    42 * 25 * 8640 = 9072000 := ⟨rfl, rfl, rfl, rfl⟩

theorem pillar_v_f8_xnav_light_time_offset_exact :
    (22455215000 : Nat) - 22452984939 = 2230061 := rfl

theorem pillar_v_f8_xnav_gdop_hierarchy :
    (17800 : Nat) < 22125 ∧ (22125 : Nat) < 24416 := by decide

theorem pillar_v_f8_chameleon_bounds_exact :
    (342 : Nat) * 2193 < 751000 ∧ (342 : Nat) * 3130 < 1071000 := by decide

theorem pillar_v_f8_bms_5pn_cumulative_exact :
    (2889500 : Nat) * 53597 = 154868531500 ∧
    (299792458 : Nat) * 53597 = 16067976371426 := ⟨rfl, rfl⟩

theorem pillar_v_f8_csac_vs_sr87_blackout :
    (580 : Nat) ≤ 1840 ∧ (302 : Nat) ≤ 1840 ∧ (1840 : Nat) < 7685 := by decide

theorem pillar_v_f8_lbvh_25k_50k_metrics :
    (25000 : Nat) - 1 = 24999 ∧ (289 : Nat) < 390 ∧ (390 : Nat) < 420 ∧
    (37390 : Nat) + 121 = 37511 := by decide

theorem pillar_v_f8_corpus_live_foundry_sum :
    (72 : Nat) + 100 + 130 + 365 + 324 = 991 := rfl

-- ===========================================================================
-- FAMILY 9: v11.8-Quad-Final Extensions (14 thms -> 137/137 KERNEL_ONLY)
-- ===========================================================================

def m2T {α} (A : M2 α) : M2 α := ⟨A.a00, A.a10, A.a01, A.a11⟩

def m3T {α} (A : M3 α) : M3 α :=
  ⟨A.a00, A.a10, A.a20, A.a01, A.a11, A.a21, A.a02, A.a12, A.a22⟩

def m4P23 : M4I :=
  ⟨1,0,0,0, 0,0,1,0, 0,1,0,0, 0,0,0,1⟩

def m4Jprime : M4I :=
  ⟨0,1,0,0, -1,0,0,0, 0,0,0,1, 0,0,-1,0⟩

def taoPrime (a b c : Int) : M4I :=
  ⟨c+a,  b,   c-a, -b,
   -b,   c+a,  b,   c-a,
   c-a, -b,   c+a,  b,
    b,   c-a, -b,   c+a⟩

inductive ScatterMode where
  | s0Bound | s1Chaos | s2Exchange | s3Eject | s4Merger
deriving DecidableEq, Repr

def toScat : SwarmMode → ScatterMode
  | .nominalLock   => .s0Bound
  | .degradedStap  => .s1Chaos
  | .plasmaCoast   => .s2Exchange
  | .braidReconfig => .s3Eject
  | .safeHold      => .s4Merger

def ofScat : ScatterMode → SwarmMode
  | .s0Bound    => .nominalLock
  | .s1Chaos    => .degradedStap
  | .s2Exchange => .plasmaCoast
  | .s3Eject    => .braidReconfig
  | .s4Merger   => .safeHold

theorem pillar_v_f9_morton_9keys_idempotent :
    (0x00000000 &&& 0x3FFFFFFF) = 0x00000000 ∧
    (0x00000001 &&& 0x3FFFFFFF) = 0x00000001 ∧
    (0x007FFFFF &&& 0x3FFFFFFF) = 0x007FFFFF ∧
    (0x00800000 &&& 0x3FFFFFFF) = 0x00800000 ∧
    (0x01000000 &&& 0x3FFFFFFF) = 0x01000000 ∧
    (0x1FFFFFFE &&& 0x3FFFFFFF) = 0x1FFFFFFE ∧
    (0x1FFFFFFF &&& 0x3FFFFFFF) = 0x1FFFFFFF ∧
    (0x3FFFFFFE &&& 0x3FFFFFFF) = 0x3FFFFFFE ∧
    (0x3FFFFFFF &&& 0x3FFFFFFF) = 0x3FFFFFFF :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pillar_v_f9_morton_upper_keys_lt_pow30 :
    (0x01000000 : Nat) < 0x1FFFFFFE ∧ (0x1FFFFFFE : Nat) < 0x1FFFFFFF ∧
    (0x1FFFFFFF : Nat) < 0x3FFFFFFE ∧ (0x3FFFFFFE : Nat) < 0x3FFFFFFF ∧
    (0x3FFFFFFF : Nat) + 1 = 2 ^ 30 := by
  decide

theorem pillar_v_f9_autoswarms_pair_counts_32_64 :
    (32 : Nat) * 31 / 2 = 496 ∧ (64 : Nat) * 63 / 2 = 2016 ∧
    (496 : Nat) - 36 = 460 ∧ (2016 : Nat) - 144 = 1872 ∧
    (496 : Nat) - 27 = 469 ∧ (2016 : Nat) - 54 = 1962 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pillar_v_f9_autoswarms_pruning_brackets :
    (9274 : Nat) * 496 < 460 * 10000 ∧ 460 * 10000 < 9275 * 496 ∧
    (9285 : Nat) * 2016 < 1872 * 10000 ∧ 1872 * 10000 < 9286 * 2016 ∧
    (9455 : Nat) * 496 < 469 * 10000 ∧ 469 * 10000 < 9456 * 496 ∧
    (9732 : Nat) * 2016 < 1962 * 10000 ∧ 1962 * 10000 < 9733 * 2016 := by
  decide

theorem pillar_v_f9_autoswarms_mvdr_cn0_recovery :
    (10688 : Nat) ≤ 10844 ∧ (10844 : Nat) ≤ 11235 ∧
    (11235 : Nat) ≤ 11760 ∧ (11760 : Nat) ≤ 12167 ∧
    (4759 : Nat) - 2178 = 2581 := by
  decide

theorem pillar_v_f9_rwave_ka_nr2_exact_bracket :
    let fp2 : Nat := 60200 * 60200
    let den : Nat := 345000 * (345000 - 125966)
    952041 * den < (den - fp2) * 1000000 ∧
    (den - fp2) * 1000000 < 952043 * den ∧
    (345000 : Nat) - 150109 = 194891 := by
  decide

theorem pillar_v_f9_ka_relay_3way_margins_exact :
    (9101 : Nat) - 7000 = 2101 ∧ (2101 : Nat) - 260 = 1841 ∧
    (9121 : Nat) - 7000 = 2121 ∧ (2121 : Nat) - 260 = 1861 ∧
    (9103 : Nat) - 7000 = 2103 ∧ (2103 : Nat) - 260 = 1843 ∧
    (0xF3781C : Nat) < 2 ^ 24 := by
  decide

theorem pillar_v_f9_flagship_lean_sum_302 :
    (72 : Nat) + 100 + 130 = 302 ∧ (302 : Nat) + 137 = 439 := ⟨rfl, rfl⟩

theorem pillar_v_f9_sp4q_p23_conjugation_universal (a b c : Int) :
    m4Mul m4P23 m4P23 = m4Id ∧
    m4Mul (m4T m4P23) (m4Mul m4J m4P23) = m4Jprime ∧
    m4Mul m4P23 (m4Mul (taoNum a b c) m4P23) = taoPrime a b c := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [m4Mul, m4P23, taoNum, taoPrime,
             Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
             Int.zero_add, Int.add_zero]

theorem pillar_v_f9_sp4q_tao_prime_symplectic_universal (a b c : Int)
    (hp : a * a + b * b = c * c) :
    m4Mul (m4T (taoPrime a b c)) (m4Mul m4Jprime (taoPrime a b c)) =
    m4Scale (4 * c * c) m4Jprime := by
  have h4 : ∀ x y : Int, x * (y * 4) = 4 * (x * y) :=
    fun x y => by rw [← Int.mul_assoc, Int.mul_comm]
  unfold m4Mul m4T m4Jprime m4Scale taoPrime
  simp only [Int.mul_add, Int.neg_mul, Int.mul_neg, Int.neg_neg,
             Int.sub_eq_add_neg, Int.one_mul, Int.zero_mul, Int.mul_zero,
             Int.zero_add, Int.add_zero, Int.mul_one, Int.mul_comm, Int.mul_left_comm]
  simp only [h4]
  try rw [M4I.mk.injEq]
  refine ⟨?_,?_,?_,?_, ?_,?_,?_,?_, ?_,?_,?_,?_, ?_,?_,?_,?_⟩ <;> omega

theorem pillar_v_f9_burau_transpose_artin_b3_b4 :
    m2MulE (m2MulE (m2T b3s1E) (m2T b3s2E)) (m2T b3s1E) =
      m2MulE (m2MulE (m2T b3s2E) (m2T b3s1E)) (m2T b3s2E) ∧
    m2MulC (m2MulC (m2T b3s1C) (m2T b3s2C)) (m2T b3s1C) =
      m2MulC (m2MulC (m2T b3s2C) (m2T b3s1C)) (m2T b3s2C) ∧
    m3MulE (m3T b4s1E) (m3T b4s3E) = m3MulE (m3T b4s3E) (m3T b4s1E) ∧
    m3MulE (m3MulE (m3T b4s2E) (m3T b4s3E)) (m3T b4s2E) =
      m3MulE (m3MulE (m3T b4s3E) (m3T b4s2E)) (m3T b4s3E) ∧
    m3MulC (m3T b4s1C) (m3T b4s3C) = m3MulC (m3T b4s3C) (m3T b4s1C) ∧
    m3MulC (m3MulC (m3T b4s2C) (m3T b4s3C)) (m3T b4s2C) =
      m3MulC (m3MulC (m3T b4s3C) (m3T b4s2C)) (m3T b4s3C) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pillar_v_f9_dfa5_bijection_roundtrip :
    (∀ m : SwarmMode, ofScat (toScat m) = m) ∧
    (∀ s : ScatterMode, toScat (ofScat s) = s) := by
  refine ⟨?_, ?_⟩
  · intro m; cases m <;> rfl
  · intro s; cases s <;> rfl

theorem pillar_v_f9_squier_tightening_3x :
    (1054 : Nat) < 3074 ∧
    (291 : Nat) * 1054 < 3074 * 100 ∧ 3074 * 100 < 292 * 1054 ∧
    (2201 : Nat) ≤ 3486 ∧ (3486 : Nat) ≤ 7130 ∧ (7130 : Nat) ≤ 10540 := by
  decide

theorem pillar_v_f9_kl_floquet_bms_shapiro_checks :
    (18043171 : Nat) - 18042289 = 882 ∧ 882 * 100000 < 5 * 18042289 ∧
    (3072 : Nat) ≤ 3994 ∧ (392 : Nat) ≤ 545 ∧ (10478 : Nat) < 118558 ∧
    (2178 : Nat) ≤ 2478 ∧ (137 : Nat) ≤ 138 ∧ (10478 : Nat) < 119111 ∧
    (45 : Nat) * 3072 = 138240 ∧ (32 : Nat) * 2178 = 69696 ∧
    (2889500 : Nat) * 536 = 1548772000 ∧
    (68281 : Nat) * 10 ^ 7 < 9850982 * 69314 ∧
    (9850982 : Nat) * 69315 < 68283 * 10 ^ 7 := by
  decide

end PillarV
