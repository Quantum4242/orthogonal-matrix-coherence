import Coherence

open scoped BigOperators
namespace OrthogonalCoherence

lemma abs_rounding_error (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |((roundSign x * roundSign y : ℤ) : ℝ) - x*y| = 1 - |x| * |y| := by
  have hxy : |x| * |y| ≤ 1 := by
    calc
      _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right hx (abs_nonneg y)
      _ ≤ 1 := by simpa using hy
  have hprod : (roundSign x : ℝ) * (roundSign y : ℝ) - x*y =
      ((roundSign x : ℝ) * (roundSign y : ℝ)) * (1 - |x| * |y|) := by
    calc
      _ = (roundSign x : ℝ) * (roundSign y : ℝ) -
          ((roundSign x : ℝ) * |x|) * ((roundSign y : ℝ) * |y|) := by
        rw [roundSign_mul_abs, roundSign_mul_abs]
      _ = _ := by ring
  rw [Int.cast_mul, hprod, abs_mul, abs_mul, abs_roundSign, abs_roundSign,
    one_mul, one_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]

lemma scalar_rigidity (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (he : |((roundSign x * roundSign y : ℤ) : ℝ) - x * y| =
      (1 - x^2) + (1 - y^2)) :
    (|x| = 0 ∨ |x| = 1) ∧ (|y| = 0 ∨ |y| = 1) := by
  rw [abs_rounding_error x y hx hy, ← sq_abs x, ← sq_abs y] at he
  rcases le_total |x| |y| with h | h
  · have h1 : |x|^2 ≤ |x| * |y| := by nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg x)]
    have h2 : |y|^2 ≤ |y| := by nlinarith [mul_le_mul_of_nonneg_left hy (abs_nonneg y)]
    have hy1 : |y| = 1 := by linarith
    rw [hy1] at he
    have hzero : |x| * (|x|-1) = 0 := by nlinarith
    refine ⟨?_, Or.inr hy1⟩
    rcases mul_eq_zero.mp hzero with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · have h1 : |y|^2 ≤ |x| * |y| := by nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg y)]
    have h2 : |x|^2 ≤ |x| := by nlinarith [mul_le_mul_of_nonneg_left hx (abs_nonneg x)]
    have hx1 : |x| = 1 := by linarith
    rw [hx1] at he
    have hzero : |y| * (|y|-1) = 0 := by nlinarith
    refine ⟨Or.inr hx1, ?_⟩
    rcases mul_eq_zero.mp hzero with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)

theorem pair_rigidity {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (hy : ∀ i, |y i| ≤ 1)
    (ho : ∑ i, x i * y i = 0)
    (he : |((∑ i, roundSign (x i) * roundSign (y i) : ℤ) : ℝ)| =
      ∑ i, ((1 - (x i)^2) + (1 - (y i)^2))) :
    ∀ i, (|x i| = 0 ∨ |x i| = 1) ∧ (|y i| = 0 ∨ |y i| = 1) := by
  let f (i : ι) : ℝ := ((roundSign (x i) * roundSign (y i) : ℤ) : ℝ) - x i*y i
  let g (i : ι) : ℝ := (1 - (x i)^2) + (1 - (y i)^2)
  have hs : ((∑ i, roundSign (x i) * roundSign (y i) : ℤ) : ℝ) = ∑ i, f i := by
    simp [f, Int.cast_sum, Finset.sum_sub_distrib, ho]
  rw [hs] at he
  have ht := Finset.abs_sum_le_sum_abs f Finset.univ
  change |∑ i, f i| ≤ ∑ i, |f i| at ht
  have hg : ∀ i, |f i| ≤ g i := fun i => scalar_deficit (x i) (y i) (hx i) (hy i)
  have hle : ∑ i, |f i| ≤ ∑ i, g i := Finset.sum_le_sum fun i _ => hg i
  change |∑ i, f i| = ∑ i, g i at he
  have hz : ∑ i, (g i - |f i|) = 0 := by rw [Finset.sum_sub_distrib]; linarith
  intro i
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hg j))).mp hz i (Finset.mem_univ i)
  exact scalar_rigidity (x i) (y i) (hx i) (hy i) (by change |f i| = g i; linarith)

/-- At the sharp scaled norm, every nonorthogonal rounded pair consists of
rows with entries of modulus zero or one. -/
lemma extremal_pair {n : ℕ} (hn : n % 4 = 2)
    (B : Fin n → Fin n → ℝ)
    (hb : ∀ i j, |B i j| ≤ 1)
    (hr : ∀ i, ∑ j, (B i j)^2 = (n:ℝ)-1)
    (ho : ∀ i j, i ≠ j → ∑ k, B i k * B j k = 0)
    (i j : Fin n) (hij : i ≠ j)
    (hd : signDot (fun k => roundSign (B i k)) (fun k => roundSign (B j k)) ≠ 0) :
    ∀ k, (|B i k| = 0 ∨ |B i k| = 1) ∧ (|B j k| = 0 ∨ |B j k| = 1) := by
  obtain ⟨u, hu⟩ := signDot_parity (fun k => roundSign (B i k)) (fun k => roundSign (B j k))
    (fun k => roundSign_cases _) (fun k => roundSign_cases _)
  have hlarge : 2 ≤ |signDot (fun k => roundSign (B i k)) (fun k => roundSign (B j k))| := by
    rw [abs_eq_max_neg]; omega
  have hl : (2:ℝ) ≤ |(signDot (fun k => roundSign (B i k)) (fun k => roundSign (B j k)) : ℝ)| := by exact_mod_cast hlarge
  have hs : ∑ k, ((1 - (B i k)^2) + (1 - (B j k)^2)) = (2:ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hr i, hr j]
    norm_num
  have hp := pair_deficit (B i) (B j) (hb i) (hb j) (ho i j hij)
  rw [hs] at hp
  change (2:ℝ) ≤ |((∑ k, roundSign (B i k) * roundSign (B j k) : ℤ) : ℝ)| at hl
  have he := le_antisymm hp hl
  apply pair_rigidity (B i) (B j) (hb i) (hb j) (ho i j hij)
  rw [hs]
  exact he

/-- Equality in the lower bound forces entries of modulus zero or one in
 the scaled matrix. Column norms are explicitly supplied; for a square
 orthogonal matrix they follow from row orthogonality. -/
theorem scaled_rigidity {n : ℕ} (hn : n % 4 = 2) (hn3 : 3 ≤ n)
    (B : Fin n → Fin n → ℝ)
    (hb : ∀ i j, |B i j| ≤ 1)
    (hr : ∀ i, ∑ j, (B i j)^2 = (n:ℝ)-1)
    (hc : ∀ j, ∑ i, (B i j)^2 = (n:ℝ)-1)
    (ho : ∀ i j, i ≠ j → ∑ k, B i k * B j k = 0) :
    ∀ i j, |B i j| = 0 ∨ |B i j| = 1 := by
  classical
  let s (i : Fin n) (j : Fin n) : ℤ := roundSign (B i j)
  have hs (i j : Fin n) : s i j = 1 ∨ s i j = -1 := roundSign_cases _
  intro i l
  by_cases h : ∃ j : Fin n, i ≠ j ∧ signDot (s i) (s j) ≠ 0
  · obtain ⟨j,hij,hd⟩ := h
    exact (extremal_pair hn B hb hr ho i j hij hd l).1
  · push Not at h
    have hother (j : Fin n) (hj : j ≠ i) : |B j l| = 0 ∨ |B j l| = 1 := by
      have hcard : 0 < (Finset.univ.erase i |>.erase j).card := by
        rw [Finset.card_erase_of_mem (by simp [hj]), Finset.card_erase_of_mem (Finset.mem_univ i)]
        simp
        omega
      obtain ⟨k,hk⟩ := Finset.card_pos.mp hcard
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hd : signDot (s j) (s k) ≠ 0 := by
        intro hd
        exact no_orthogonal_sign_triple hn (s i) (s j) (s k) (hs i) (hs j) (hs k)
          (h j (Ne.symm hj)) (h k (Ne.symm hki)) hd
      exact (extremal_pair hn B hb hr ho j k (Ne.symm hkj) hd l).1
    let T := Finset.univ.erase i
    let U := T.filter (fun j => |B j l| = 1)
    have hsum : ∑ j ∈ T, (B j l)^2 = (U.card:ℝ) := by
      calc
        _ = ∑ j ∈ T, if |B j l|=1 then (1:ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          rcases hother j (Finset.mem_erase.mp hj).1 with h0 | h1
          · rw [← sq_abs, h0]; norm_num
          · rw [← sq_abs, h1]; norm_num
        _ = _ := by simp [U]
    have hsplit : (B i l)^2 + (U.card:ℝ) = (n:ℝ)-1 := by
      rw [← hsum, add_comm]
      exact (Finset.sum_erase_add Finset.univ (fun j : Fin n => (B j l)^2) (Finset.mem_univ i)).trans (hc l)
    have hnon : (0:ℝ) ≤ (B i l)^2 := sq_nonneg _
    have hle : (B i l)^2 ≤ 1 := by rw [← sq_abs]; nlinarith [mul_le_mul_of_nonneg_left (hb i l) (abs_nonneg (B i l))]
    have hClo : U.card ≤ n-1 := by
      have hc' : (U.card:ℝ)+1 ≤ (n:ℝ) := by linarith
      have hnat : U.card+1 ≤ n := by exact_mod_cast hc'
      omega
    have hChi : n-2 ≤ U.card := by
      have hc' : (n:ℝ) ≤ (U.card:ℝ)+2 := by linarith
      have hnat : n ≤ U.card+2 := by exact_mod_cast hc'
      omega
    have hcases : U.card = n-1 ∨ U.card = n-2 := by omega
    rcases hcases with h0 | h1
    · left
      have hcast : (U.card:ℝ)=(n:ℝ)-1 := by rw [h0, Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
      have hzero : (B i l)^2=0 := by linarith
      exact abs_eq_zero.mpr (sq_eq_zero_iff.mp hzero)
    · right
      have hcast : (U.card:ℝ)=(n:ℝ)-2 := by rw [h1, Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
      have hone : (B i l)^2=1 := by linarith
      rw [← sq_abs] at hone
      nlinarith [abs_nonneg (B i l), hb i l]

lemma zero_count {n : ℕ} (x : Fin n → ℝ)
    (hx : ∀ j, |x j| = 0 ∨ |x j| = 1)
    (hr : ∑ j, (x j)^2 = (n:ℝ)-1) :
    (Finset.univ.filter (fun j => x j = 0)).card = 1 := by
  classical
  let Z := Finset.univ.filter (fun j => x j = 0)
  have hsum : (∑ j, (x j)^2) + (Z.card:ℝ) = n := by
    calc
      _ = ∑ j : Fin n, ((x j)^2 + (if x j=0 then (1:ℝ) else 0)) := by
        rw [Finset.sum_add_distrib]
        simp [Z]
      _ = ∑ _j : Fin n, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        rcases hx j with h | h
        · simp [abs_eq_zero.mp h]
        · have hn : x j ≠ 0 := by intro hz; simp [hz] at h
          rw [← sq_abs, h]
          simp [hn]
      _ = _ := by simp
  rw [hr] at hsum
  have hcard : (Z.card:ℝ)=1 := by linarith
  exact_mod_cast hcard

/-- Equality matrices have exactly one zero in each row and column and
all remaining entries of modulus one, so permuting the zero positions
onto the diagonal produces a conference matrix. -/
theorem conference_zero_pattern {n : ℕ} (hn : n % 4 = 2) (hn3 : 3 ≤ n)
    (B : Fin n → Fin n → ℝ)
    (hb : ∀ i j, |B i j| ≤ 1)
    (hr : ∀ i, ∑ j, (B i j)^2 = (n:ℝ)-1)
    (hc : ∀ j, ∑ i, (B i j)^2 = (n:ℝ)-1)
    (ho : ∀ i j, i ≠ j → ∑ k, B i k * B j k = 0) :
    (∀ i, (Finset.univ.filter (fun j => B i j = 0)).card = 1) ∧
    (∀ j, (Finset.univ.filter (fun i => B i j = 0)).card = 1) := by
  have h := scaled_rigidity hn hn3 B hb hr hc ho
  exact ⟨fun i => zero_count (B i) (h i) (hr i),
    fun j => zero_count (fun i => B i j) (fun i => h i j) (hc j)⟩

lemma scalar_odd_deficit (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hxl : 1/2 ≤ |x|) (hyl : 1/2 ≤ |y|) :
    |((roundSign x * roundSign y : ℤ) : ℝ)-x*y| ≤
      (2/3) * ((1-x^2)+(1-y^2)) := by
  rw [abs_rounding_error x y hx hy, ← sq_abs x, ← sq_abs y]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxl) (sub_nonneg.mpr hx),
    mul_nonneg (sub_nonneg.mpr hyl) (sub_nonneg.mpr hy),
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]

/-- For odd order, the scaled row norm is at most n-3/4. -/
theorem scaled_odd_bound {n : ℕ} (hn : n % 2 = 1) (hn3 : 3 ≤ n)
    (B : Fin n → Fin n → ℝ) (R : ℝ)
    (hb : ∀ i j, |B i j| ≤ 1)
    (hr : ∀ i, ∑ j, (B i j)^2 = R)
    (ho : ∀ i j, i ≠ j → ∑ k, B i k * B j k = 0) :
    R ≤ (n:ℝ)-3/4 := by
  classical
  by_contra! hR
  have hmin (i j : Fin n) : (1/2:ℝ) ≤ |B i j| := by
    have hrest : ∑ k ∈ Finset.univ.erase j, (B i k)^2 ≤ ((Finset.univ.erase j).card:ℝ) := by
      calc
        _ ≤ ∑ k ∈ Finset.univ.erase j, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro k _
          rw [← sq_abs]
          nlinarith [mul_le_mul_of_nonneg_left (hb i k) (abs_nonneg (B i k))]
        _ = _ := by simp
    have hsum := (Finset.sum_erase_add Finset.univ (fun k : Fin n => (B i k)^2) (Finset.mem_univ j)).trans (hr i)
    rw [Finset.card_erase_of_mem (Finset.mem_univ j)] at hrest
    simp [Nat.cast_sub (by omega : 1 ≤ n)] at hrest
    rw [hr i, ← sq_abs] at hrest
    by_contra! hbade
    have hsq : |B i j|^2 < 1/4 := by
      nlinarith [mul_pos (sub_pos.mpr hbade) (by positivity : 0 < 1/2 + |B i j|)]
    linarith
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  let x := B i
  let y := B j
  obtain ⟨k,hk⟩ := signDot_parity (fun l => roundSign (x l)) (fun l => roundSign (y l))
    (fun l => roundSign_cases _) (fun l => roundSign_cases _)
  have hlarge : 1 ≤ |signDot (fun l => roundSign (x l)) (fun l => roundSign (y l))| := by
    rw [abs_eq_max_neg]; omega
  have hreal : (1:ℝ) ≤ |(signDot (fun l => roundSign (x l)) (fun l => roundSign (y l)) : ℝ)| := by exact_mod_cast hlarge
  let f (l : Fin n) : ℝ := ((roundSign (x l)*roundSign (y l):ℤ):ℝ)-x l*y l
  have he : (signDot (fun l => roundSign (x l)) (fun l => roundSign (y l)) : ℝ) = ∑ l, f l := by
    have h0 : ∑ l, x l*y l=0 := ho i j hij
    simp [f, signDot, Int.cast_sum, Finset.sum_sub_distrib, h0]
  rw [he] at hreal
  have hh : |∑ l, f l| ≤ ∑ l, |f l| := Finset.abs_sum_le_sum_abs _ _
  have hterm : ∑ l, |f l| ≤ ∑ l, (2/3:ℝ)*((1-(x l)^2)+(1-(y l)^2)) :=
    Finset.sum_le_sum fun l _ => scalar_odd_deficit _ _ (hb i l) (hb j l) (hmin i l) (hmin j l)
  have htotal : ∑ l, (2/3:ℝ)*((1-(x l)^2)+(1-(y l)^2)) = (4/3:ℝ)*((n:ℝ)-R) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    simp [x,y,hr]
    ring
  rw [htotal] at hterm
  linarith

/-- Odd-order coherence bound with the original (unscaled) row norm. -/
theorem odd_coherence_lower {n : ℕ} (hn : n%2=1) (hn3 : 3≤n)
    (O : Fin n → Fin n → ℝ) (c : ℝ) (hc : 0<c)
    (hb : ∀ i j, |O i j|≤c)
    (hr : ∀ i, ∑ j, (O i j)^2=1)
    (ho : ∀ i j, i≠j → ∑ k, O i k*O j k=0) :
    1 ≤ ((n:ℝ)-3/4)*c^2 := by
  let B (i j : Fin n) := O i j/c
  have hB : ∀ i j, |B i j|≤1 := by
    intro i j
    simp only [B,abs_div,abs_of_pos hc]
    exact (div_le_one hc).2 (hb i j)
  have hR : ∀ i, ∑ j, (B i j)^2=1/c^2 := by
    intro i
    simp [B,div_pow,← Finset.sum_div,hr i]
  have hO : ∀ i j, i≠j → ∑ k, B i k*B j k=0 := by
    intro i j hij
    simp [B,div_mul_div_comm,← Finset.sum_div,ho i j hij]
  exact (div_le_iff₀ (sq_pos_of_pos hc)).mp (scaled_odd_bound hn hn3 B (1/c^2) hB hR hO)

#print axioms odd_coherence_lower
#print axioms conference_zero_pattern
#print axioms scaled_odd_bound
#print axioms extremal_pair
#print axioms scaled_rigidity
end OrthogonalCoherence
