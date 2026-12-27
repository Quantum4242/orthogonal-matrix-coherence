import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace OrthogonalCoherence

noncomputable def roundSign (x : ℝ) : ℤ := if 0 ≤ x then 1 else -1

lemma roundSign_cases (x : ℝ) : roundSign x = 1 ∨ roundSign x = -1 := by
  unfold roundSign
  split <;> simp

lemma roundSign_mul_abs (x : ℝ) : (roundSign x : ℝ) * |x| = x := by
  by_cases h : 0 ≤ x
  · simp [roundSign, h, abs_of_nonneg h]
  · simp [roundSign, h, abs_of_neg (lt_of_not_ge h)]

lemma abs_roundSign (x : ℝ) : |(roundSign x : ℝ)| = 1 := by
  rcases roundSign_cases x with h | h <;> simp [h]

lemma scalar_deficit (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |((roundSign x * roundSign y : ℤ) : ℝ) - x * y| ≤
      (1 - x ^ 2) + (1 - y ^ 2) := by
  have hx0 := abs_nonneg x
  have hy0 := abs_nonneg y
  have hxy : |x| * |y| ≤ 1 := by
    calc
      |x| * |y| ≤ 1 * |y| := mul_le_mul_of_nonneg_right hx hy0
      _ ≤ 1 := by simpa using hy
  have hsqx : |x| ^ 2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hx hx0]
  have hsqy : |y| ^ 2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hy hy0]
  have hmax : |x| ^ 2 + |y| ^ 2 - |x| * |y| ≤ 1 := by
    rcases le_total |x| |y| with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h hx0]
    · nlinarith [mul_le_mul_of_nonneg_left h hy0]
  have hprod : (roundSign x : ℝ) * (roundSign y : ℝ) - x*y =
      ((roundSign x : ℝ) * (roundSign y : ℝ)) * (1 - |x| * |y|) := by
    calc
      _ = (roundSign x : ℝ) * (roundSign y : ℝ) -
          ((roundSign x : ℝ) * |x|) * ((roundSign y : ℝ) * |y|) := by
        rw [roundSign_mul_abs, roundSign_mul_abs]
      _ = _ := by ring
  rw [Int.cast_mul, hprod, abs_mul, abs_mul, abs_roundSign, abs_roundSign,
    one_mul, one_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]
  rw [← sq_abs x, ← sq_abs y]
  linarith

theorem pair_deficit {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (ho : ∑ i, x i * y i = 0) :
    |((∑ i, roundSign (x i) * roundSign (y i) : ℤ) : ℝ)| ≤
      ∑ i, ((1 - (x i)^2) + (1 - (y i)^2)) := by
  have heq : ((∑ i, roundSign (x i) * roundSign (y i) : ℤ) : ℝ) =
      ∑ i, (((roundSign (x i) * roundSign (y i) : ℤ) : ℝ) - x i*y i) := by
    rw [Finset.sum_sub_distrib, ho, sub_zero, Int.cast_sum]
  rw [heq]
  calc
    _ ≤ ∑ i, |((roundSign (x i) * roundSign (y i) : ℤ) : ℝ) - x i*y i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => scalar_deficit (x i) (y i) (hx i) (hy i)

def signDot {n : ℕ} (x y : Fin n → ℤ) : ℤ := ∑ i, x i * y i

lemma signDot_parity {n : ℕ} (x y : Fin n → ℤ)
    (hx : ∀ i, x i = 1 ∨ x i = -1) (hy : ∀ i, y i = 1 ∨ y i = -1) :
    ∃ k : ℤ, signDot x y = (n : ℤ) - 2 * k := by
  refine ⟨∑ i, if x i * y i = 1 then (0 : ℤ) else 1, ?_⟩
  unfold signDot
  calc
    ∑ i, x i * y i = ∑ i, (1 - 2 * (if x i * y i = 1 then (0 : ℤ) else 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hx i with h | h <;> rcases hy i with h' | h' <;> norm_num [h,h']
    _ = _ := by simp [Finset.sum_sub_distrib, Finset.mul_sum]

lemma no_orthogonal_sign_triple {n : ℕ} (hn : n % 4 = 2)
    (x y z : Fin n → ℤ)
    (hx : ∀ i, x i = 1 ∨ x i = -1)
    (hy : ∀ i, y i = 1 ∨ y i = -1)
    (hz : ∀ i, z i = 1 ∨ z i = -1)
    (hxy : signDot x y = 0) (hxz : signDot x z = 0) (hyz : signDot y z = 0) : False := by
  let k : ℤ := ∑ i, if x i * y i = -1 ∧ x i*z i = -1 then (1 : ℤ) else 0
  have hfour : ∑ i, (1 - x i*y i)*(1-x i*z i) = 4*k := by
    unfold k
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rcases hx i with h | h <;> rcases hy i with h' | h' <;>
      rcases hz i with h'' | h'' <;> norm_num [h,h',h'']
  have hs : ∑ i, (1 - x i*y i)*(1-x i*z i) = (n:ℤ) := by
    calc
      _ = ∑ i, (1 - x i*y i-x i*z i+y i*z i) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases hx i with h | h <;> rw [h] <;> ring
      _ = _ := by
        unfold signDot at hxy hxz hyz
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, hxy, hxz, hyz]
  omega

/-- A scaled orthogonal array with entries of modulus at most 1 has common
row squared norm at most n-1 for n = 2 modulo 4, n at least 6. -/
theorem scaled_orthogonal_bound {n : ℕ} (hn : n % 4 = 2) (hn3 : 3 ≤ n)
    (B : Fin n → Fin n → ℝ) (R : ℝ)
    (hb : ∀ i j, |B i j| ≤ 1)
    (hr : ∀ i, ∑ j, (B i j)^2 = R)
    (ho : ∀ i j, i ≠ j → ∑ k, B i k * B j k = 0) :
    R ≤ (n : ℝ) - 1 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let k : Fin n := ⟨2, by omega⟩
  let s (v : Fin n) (l : Fin n) : ℤ := roundSign (B v l)
  have hsign (v l : Fin n) : s v l = 1 ∨ s v l = -1 := roundSign_cases _
  have hpair (a b : Fin n) (hab : a ≠ b) (hd : signDot (s a) (s b) ≠ 0) :
      R ≤ (n : ℝ) - 1 := by
    obtain ⟨u, hu⟩ := signDot_parity (s a) (s b) (hsign a) (hsign b)
    have hlarge : 2 ≤ |signDot (s a) (s b)| := by
      rw [abs_eq_max_neg]
      omega
    have hreal : (2 : ℝ) ≤ |(signDot (s a) (s b) : ℝ)| := by exact_mod_cast hlarge
    have hbnd := pair_deficit (B a) (B b) (hb a) (hb b) (ho a b hab)
    change |(signDot (s a) (s b) : ℝ)| ≤ _ at hbnd
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      hr a, hr b] at hbnd
    simp at hbnd
    linarith
  by_cases hij : signDot (s i) (s j) = 0
  · by_cases hik : signDot (s i) (s k) = 0
    · by_cases hjk : signDot (s j) (s k) = 0
      · exact (no_orthogonal_sign_triple hn (s i) (s j) (s k) (hsign i) (hsign j) (hsign k) hij hik hjk).elim
      · exact hpair j k (by intro h; have := congrArg Fin.val h; simp [j,k] at this) hjk
    · exact hpair i k (by intro h; have := congrArg Fin.val h; simp [i,k] at this) hik
  · exact hpair i j (by intro h; have := congrArg Fin.val h; simp [i,j] at this) hij

/-- Coherence lower bound, stated without square roots: every entrywise
upper bound c on an orthogonal matrix obeys 1 ≤ (n-1)c². -/
theorem conference_coherence_lower {n : ℕ} (hn : n % 4 = 2) (hn3 : 3 ≤ n)
    (O : Fin n → Fin n → ℝ) (c : ℝ) (hc : 0 < c)
    (hb : ∀ i j, |O i j| ≤ c)
    (hr : ∀ i, ∑ j, (O i j)^2 = 1)
    (ho : ∀ i j, i ≠ j → ∑ k, O i k * O j k = 0) :
    1 ≤ ((n:ℝ)-1)*c^2 := by
  let B (i j : Fin n) := O i j / c
  have hB : ∀ i j, |B i j| ≤ 1 := by
    intro i j
    simp only [B, abs_div, abs_of_pos hc]
    exact (div_le_one hc).2 (hb i j)
  have hR : ∀ i, ∑ j, (B i j)^2 = 1 / c^2 := by
    intro i
    simp [B, div_pow, ← Finset.sum_div, hr i]
  have hO : ∀ i j, i ≠ j → ∑ k, B i k * B j k = 0 := by
    intro i j hij
    simp [B, div_mul_div_comm, ← Finset.sum_div, ho i j hij]
  exact (div_le_iff₀ (sq_pos_of_pos hc)).mp (scaled_orthogonal_bound hn hn3 B (1/c^2) hB hR hO)

#print axioms conference_coherence_lower

end OrthogonalCoherence
