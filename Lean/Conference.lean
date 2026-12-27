import Rigidity

open scoped BigOperators
namespace OrthogonalCoherence

/-- A normalized integral conference array of order 2 mod 4 is symmetric. -/
theorem normalized_conference_symmetric {n : ℕ} (hn : n % 4 = 2)
    (C : Fin n → Fin n → ℤ) (a : Fin n)
    (hd : ∀ i, C i i = 0)
    (hs : ∀ i j, i ≠ j → C i j = 1 ∨ C i j = -1)
    (hrow : ∀ j, j ≠ a → C a j = 1)
    (hcol : ∀ i, i ≠ a → C i a = 1)
    (ho : ∀ i j, i ≠ j → ∑ k, C i k * C j k = 0) :
    ∀ i j, C i j = C j i := by
  classical
  have hsum (i : Fin n) (hi : i ≠ a) : ∑ k, C i k = 1 := by
    have h := ho i a hi
    have hident : (∑ k, C i k * C a k) = ∑ k, (C i k - if k=a then (1:ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k=a
      · subst k
        simp [hd a, hcol i hi]
      · simp [hk,hrow k hk]
    rw [hident,Finset.sum_sub_distrib] at h
    simp at h
    omega
  intro i j
  by_cases hij : i=j
  · subst j; rfl
  by_cases hi : i=a
  · subst i; rw [hrow j (Ne.symm hij), hcol j (Ne.symm hij)]
  by_cases hj : j=a
  · subst j; rw [hcol i hij,hrow i hij]
  let K : ℤ := ∑ k, if C i k = -1 ∧ C j k = -1 then (1:ℤ) else 0
  have hprod : ∑ k, (1-C i k)*(1-C j k) = (n:ℤ)-2 := by
    calc
      _ = ∑ k, (1-C i k-C j k+C i k*C j k) := by
        apply Finset.sum_congr rfl; intro k _; ring
      _ = _ := by simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,hsum i hi,hsum j hj,ho i j hij]; ring
  have hformula : ∑ k, (1-C i k)*(1-C j k) =
      4*K+(1-C j i)+(1-C i j) := by
    unfold K
    rw [Finset.mul_sum]
    calc
      _ = ∑ k, (4*(if C i k = -1 ∧ C j k = -1 then (1:ℤ) else 0) +
         (if k=i then 1-C j i else 0)+(if k=j then 1-C i j else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hki : k=i
        · subst k; simp [hd i, hij]
        by_cases hkj : k=j
        · subst k; simp [hd j, Ne.symm hij]
        · rcases hs i k (Ne.symm hki) with h | h <;>
            rcases hs j k (Ne.symm hkj) with h' | h' <;> norm_num [h,h',hki,hkj]
      _ = _ := by simp [Finset.sum_add_distrib]
  rw [hprod] at hformula
  rcases hs i j hij with h | h <;> rcases hs j i (Ne.symm hij) with h' | h'
  · omega
  · omega
  · omega
  · omega

/-- The conference bound is attained by normalizing any conference array;
combined with `conference_coherence_lower` this gives the exact minimax value. -/
theorem conference_attains {n : ℕ} (hn3 : 3 ≤ n) (C : Fin n → Fin n → ℝ)
    (hb : ∀ i j, |C i j| ≤ 1)
    (hr : ∀ i, ∑ j, (C i j)^2 = (n:ℝ)-1)
    (ho : ∀ i j, i ≠ j → ∑ k, C i k*C j k = 0) :
    ∃ O : Fin n → Fin n → ℝ,
      (∀ i j, |O i j| ≤ 1 / Real.sqrt ((n:ℝ)-1)) ∧
      (∀ i, ∑ j, (O i j)^2 = 1) ∧
      (∀ i j, i ≠ j → ∑ k, O i k*O j k = 0) := by
  have hpos : 0 < (n:ℝ)-1 := by
    have h1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    linarith
  let s := Real.sqrt ((n:ℝ)-1)
  have hs : 0<s := Real.sqrt_pos.2 hpos
  have hss : s^2=(n:ℝ)-1 := Real.sq_sqrt hpos.le
  refine ⟨fun i j => C i j/s, ?_, ?_, ?_⟩
  · intro i j; rw [abs_div, abs_of_pos hs]; exact div_le_div_of_nonneg_right (hb i j) hs.le
  · intro i; simp [div_pow, ← Finset.sum_div, hr i,hss, ne_of_gt hpos]
  · intro i j hij; simp [div_mul_div_comm, ← Finset.sum_div, ho i j hij]

noncomputable def intEntry (x : ℝ) : ℤ := if x=0 then 0 else roundSign x

lemma intEntry_cast (x : ℝ) (hx : |x|=0 ∨ |x|=1) : (intEntry x : ℝ) = x := by
  rcases hx with h | h
  · simp [intEntry, abs_eq_zero.mp h]
  · have hn : x≠0 := by intro he; simp [he] at h
    simp only [intEntry, hn]
    simpa [h] using roundSign_mul_abs x

lemma intEntry_offdiag (x : ℝ) (hx : x≠0) : intEntry x=1 ∨ intEntry x= -1 := by
  simpa [intEntry,hx] using roundSign_cases x

/-- Extract a conference array by permuting the unique zero in each row
onto its diagonal, without changing any other entry. -/
theorem conference_extract {n : ℕ} (hn : n%4=2) (hn3 : 3≤n)
    (B : Fin n → Fin n → ℝ)
    (hb : ∀ i j, |B i j| ≤ 1)
    (hr : ∀ i, ∑ j, (B i j)^2=(n:ℝ)-1)
    (hc : ∀ j, ∑ i, (B i j)^2=(n:ℝ)-1)
    (ho : ∀ i j, i≠j → ∑ k, B i k*B j k=0) :
    ∃ (e : Fin n ≃ Fin n) (C : Fin n → Fin n → ℤ),
      (∀ i j, (C i j:ℝ)=B i (e j)) ∧
      (∀ i, C i i=0) ∧
      (∀ i j, i≠j → C i j=1∨C i j= -1) ∧
      (∀ i j, i≠j → ∑ k, C i k*C j k=0) ∧
      (∀ i, ∑ j, (C i j)^2=(n:ℤ)-1) := by
  classical
  obtain ⟨hrow,hcol⟩ := conference_zero_pattern hn hn3 B hb hr hc ho
  have hsingle (i : Fin n) : ∃ j, Finset.univ.filter (fun k => B i k=0)={j} := Finset.card_eq_one.mp (hrow i)
  let z (i : Fin n) : Fin n := Classical.choose (hsingle i)
  have hZ (i k : Fin n) : B i k=0 ↔ k=z i := by
    have h := Classical.choose_spec (hsingle i)
    change Finset.univ.filter (fun k => B i k=0)={z i} at h
    have hmem : k ∈ Finset.univ.filter (fun l => B i l=0) ↔ k ∈ ({z i}:Finset _) := by rw [h]
    simpa using hmem
  have hinj : Function.Injective z := by
    intro i j hij
    obtain ⟨k,hk⟩ := Finset.card_eq_one.mp (hcol (z i))
    have hi : B i (z i)=0 := (hZ i (z i)).2 rfl
    have hj : B j (z i)=0 := (hZ j (z i)).2 hij
    have him : i∈Finset.univ.filter (fun l => B l (z i)=0) := by simp [hi]
    have hjm : j∈Finset.univ.filter (fun l => B l (z i)=0) := by simp [hj]
    rw [hk] at him hjm
    exact (Finset.mem_singleton.mp him).trans (Finset.mem_singleton.mp hjm).symm
  let e : Fin n ≃ Fin n := Equiv.ofBijective z ⟨hinj,Finite.surjective_of_injective hinj⟩
  let C (i j : Fin n) : ℤ := intEntry (B i (e j))
  have hbinary := scaled_rigidity hn hn3 B hb hr hc ho
  have hcast (i j : Fin n) : (C i j:ℝ)=B i (e j) := intEntry_cast _ (hbinary i (e j))
  refine ⟨e,C,hcast,?_,?_,?_,?_⟩
  · intro i; have hzero : B i (e i)=0 := (hZ i (z i)).2 rfl
    simp [C,intEntry,hzero]
  · intro i j hij
    apply intEntry_offdiag
    intro hz
    exact hij (hinj ((hZ i (z j)).1 hz).symm)
  · intro i j hij
    apply (Int.cast_injective (α:=ℝ))
    push_cast
    simp only [hcast]
    exact (e.sum_comp (fun k => B i k*B j k)).trans (ho i j hij)
  · intro i
    apply (Int.cast_injective (α:=ℝ))
    push_cast
    simp only [hcast]
    exact (e.sum_comp (fun k => (B i k)^2)).trans (hr i)

/-- Normalize row and column signs of an integral conference array. -/
theorem normalize_conference {n : ℕ} (hn : n%4=2) (C : Fin n → Fin n → ℤ)
    (a : Fin n) (hd : ∀ i, C i i=0)
    (hs : ∀ i j, i≠j → C i j=1∨C i j= -1)
    (ho : ∀ i j, i≠j → ∑ k, C i k*C j k=0)
    (hr : ∀ i, ∑ j, (C i j)^2=(n:ℤ)-1) :
    ∃ (r c : Fin n → ℤ) (D : Fin n → Fin n → ℤ),
      (∀ i, r i=1∨r i= -1) ∧ (∀ j, c j=1∨c j= -1) ∧
      (∀ i j, D i j=r i*C i j*c j) ∧
      (∀ i, D i i=0) ∧ (∀ i j, i≠j → D i j=1∨D i j= -1) ∧
      (∀ i j, D i j=D j i) ∧
      (∀ i j, i≠j → ∑ k, D i k*D j k=0) ∧
      (∀ i, ∑ j, (D i j)^2=(n:ℤ)-1) := by
  let r (i : Fin n) := if i=a then (1:ℤ) else C i a
  let c (j : Fin n) := if j=a then (1:ℤ) else C a j
  let D (i j : Fin n) := r i*C i j*c j
  have hR (i) : r i=1∨r i= -1 := by
    by_cases hi : i=a
    · simp [r,hi]
    · simpa [r,hi] using hs i a hi
  have hC (j) : c j=1∨c j= -1 := by
    by_cases hj : j=a
    · simp [c,hj]
    · simpa [c,hj] using hs a j (Ne.symm hj)
  have hDdiag (i) : D i i=0 := by simp [D,hd i]
  have hDsign (i j) (hij : i≠j) : D i j=1∨D i j= -1 := by
    rcases hR i with h|h <;> rcases hC j with h'|h' <;> rcases hs i j hij with h''|h'' <;> norm_num [D,h,h',h'']
  have hDrow (j) (hj : j≠a) : D a j=1 := by
    rcases hs a j (Ne.symm hj) with h|h <;> norm_num [D,r,c,hj,h]
  have hDcol (i) (hi : i≠a) : D i a=1 := by
    rcases hs i a hi with h|h <;> norm_num [D,r,c,hi,h]
  have hDo (i j) (hij : i≠j) : ∑ k, D i k*D j k=0 := by
    calc
      _ = ∑ k, (r i*r j)*(C i k*C j k) := by
        apply Finset.sum_congr rfl
        intro k _
        rcases hC k with h|h <;> simp [D,h] <;> ring
      _ = _ := by rw [← Finset.mul_sum,ho i j hij]; ring
  have hDr (i) : ∑ j, (D i j)^2 = (n:ℤ)-1 := by
    calc
      _ = ∑ j, (C i j)^2 := by
        apply Finset.sum_congr rfl
        intro j _
        rcases hR i with h|h <;> rcases hC j with h'|h' <;> simp [D,h,h']
      _ = _ := hr i
  exact ⟨r,c,D,hR,hC,fun _ _=>rfl,hDdiag,hDsign,
    normalized_conference_symmetric hn D a hDdiag hDsign hDrow hDcol hDo,hDo,hDr⟩

def IsScaledOrthogonal (n : ℕ) (B : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, |B i j|≤1) ∧
  (∀ i, ∑ j, (B i j)^2=(n:ℝ)-1) ∧
  (∀ j, ∑ i, (B i j)^2=(n:ℝ)-1) ∧
  (∀ i j, i≠j → ∑ k, B i k*B j k=0)

def IsSymmetricConference (n : ℕ) (C : Fin n → Fin n → ℤ) : Prop :=
  (∀ i, C i i=0) ∧ (∀ i j, i≠j → C i j=1∨C i j= -1) ∧
  (∀ i j, C i j=C j i) ∧ (∀ i j, i≠j → ∑ k, C i k*C j k=0) ∧
  (∀ i, ∑ j, (C i j)^2=(n:ℤ)-1)

/-- Complete equality characterization, including signed row and column
normalization. The permutation e reorders the columns of the scaled matrix. -/
theorem conference_equality_rigidity {n : ℕ} (hn : n%4=2) (hn3 : 3≤n)
    (B : Fin n → Fin n → ℝ) (hB : IsScaledOrthogonal n B) :
    ∃ (e : Fin n ≃ Fin n) (r c : Fin n → ℤ) (D : Fin n → Fin n → ℤ),
      (∀ i, r i=1∨r i= -1) ∧ (∀ j, c j=1∨c j= -1) ∧
      (∀ i j, (D i j:ℝ)=(r i:ℝ)*B i (e j)*(c j:ℝ)) ∧ IsSymmetricConference n D := by
  obtain ⟨hb,hr,hc,ho⟩ := hB
  obtain ⟨e,C,hcast,hd,hs,hO,hR⟩ := conference_extract hn hn3 B hb hr hc ho
  let a : Fin n := ⟨0,by omega⟩
  obtain ⟨r,c,D,hsgnr,hsgnc,hformula,hdiag,hoff,hsym,hort,hnorm⟩ :=
    normalize_conference hn C a hd hs hO hR
  refine ⟨e,r,c,D,hsgnr,hsgnc,?_,hdiag,hoff,hsym,hort,hnorm⟩
  intro i j
  rw [hformula i j,Int.cast_mul,Int.cast_mul,hcast i j]

/-- Equality is attainable if and only if a symmetric conference matrix exists. -/
theorem conference_equality_iff {n : ℕ} (hn : n%4=2) (hn3 : 3≤n) :
    (∃ B : Fin n → Fin n → ℝ, IsScaledOrthogonal n B) ↔
      (∃ C : Fin n → Fin n → ℤ, IsSymmetricConference n C) := by
  constructor
  · rintro ⟨B,hB⟩
    obtain ⟨e,r,c,D,_,_,_,hD⟩ := conference_equality_rigidity hn hn3 B hB
    exact ⟨D,hD⟩
  · rintro ⟨C,hd,hs,hsym,ho,hr⟩
    let B (i j : Fin n) : ℝ := C i j
    refine ⟨B,?_,?_,?_,?_⟩
    · intro i j
      by_cases h : i=j
      · subst j; simp [B,hd i]
      · rcases hs i j h with h'|h' <;> simp [B,h']
    · intro i
      have h : ∑ j, ((C i j:ℤ):ℝ)^2=((n:ℝ)-1) := by exact_mod_cast hr i
      exact h
    · intro j
      calc
        ∑ i, (B i j)^2 = ∑ i, ((C j i:ℤ):ℝ)^2 := by
          apply Finset.sum_congr rfl; intro i _; simp only [B,hsym i j]
        _ = _ := by exact_mod_cast hr j
    · intro i j hij
      change ∑ k, (C i k:ℝ)*(C j k:ℝ)=0
      exact_mod_cast ho i j hij

#print axioms conference_equality_rigidity
#print axioms conference_equality_iff
#print axioms conference_extract
#print axioms normalized_conference_symmetric
#print axioms conference_attains
end OrthogonalCoherence
