import Mathlib

/-!
# Sharp cubic theorem by Rolle and Descartes

Write U = g' = B(x-s)²+a, y = g(x)-r, f'(g(x)) = A y²+c.
After the first Rolle step divide (f ∘ g - id)' by U, obtaining Q.
Then Q' = (2 A U) R with R = y + (B/A)(x-s)/U³.
All zeros of R are on the same side of s. On that half-line U is injective.
Finally A U⁴ R' = A U⁵ - 5 B U + 6 B a has at most two positive U-roots
by Descartes. This version works directly in the original coordinates.
-/

noncomputable section
open Polynomial Set

def IsStrictlyMonotonePoly (p : ℝ[X]) : Prop :=
  ∀ x : ℝ, 0 < (derivative p).eval x

namespace Cubic

/-- Rolle on all consecutive gaps, retaining location as well as count. -/
lemma rolle {f : ℝ → ℝ} (hf : Differentiable ℝ f) (s : Finset ℝ)
    (hs : ∀ x ∈ s, f x = 0) :
    ∃ t : Finset ℝ, s.card ≤ t.card + 1 ∧
      (∀ z ∈ t, deriv f z = 0) ∧
      (∀ z ∈ t, ∃ x ∈ s, ∃ y ∈ s, z ∈ Ioo x y) := by
  rcases s.eq_empty_or_nonempty with h | h
  · exact ⟨∅, by simp [h]⟩
  let m := s.max' h
  have hm : m ∈ s := s.max'_mem h
  have obtain_gap : ∀ x ∈ s.erase m, ∃ z, deriv f z = 0 ∧ x < z ∧ z < m ∧
      ∀ y ∈ s, x < y → z < y := by
    intro x hx
    obtain ⟨hne, hxs⟩ := Finset.mem_erase.mp hx
    have hxm : x < m := lt_of_le_of_ne (s.le_max' x hxs) hne
    let v := s.filter (x < ·)
    have hv : v.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, hxm⟩⟩
    let y := v.min' hv
    obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp (show y ∈ v from v.min'_mem hv)
    obtain ⟨z, hz, hd⟩ := exists_deriv_eq_zero hxy hf.continuous.continuousOn
      ((hs _ hxs).trans (hs _ hy).symm)
    exact ⟨z, hd, hz.1, hz.2.trans_le (s.le_max' y hy), fun w hw h =>
      hz.2.trans_le (v.min'_le w (Finset.mem_filter.mpr ⟨hw,h⟩))⟩
  choose! g hg hl hr hlt using obtain_gap
  have hmono : StrictMonoOn g ↑(s.erase m) := by
    intro x hx y hy h
    exact (hlt x hx y (Finset.mem_erase.mp hy).2 h).trans (hl y hy)
  refine ⟨(s.erase m).image g, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hmono.injOn, Finset.card_erase_of_mem hm]
    omega
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hg x hx
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨x, (Finset.mem_erase.mp hx).2, m, hm, hl x hx, hr x hx⟩

/-- Descartes for the trinomial obtained after differentiating R. -/
lemma trinomial {A B a : ℝ} (hA : 0 < A) (hB : 0 < B)
    (s : Finset ℝ) (hs : ∀ x ∈ s, 0 < x ∧ A*x^5 - 5*B*x + 6*B*a = 0) :
    s.card ≤ 2 := by
  let q : ℝ[X] := C (-5*B) * X + C (6*B*a)
  let p : ℝ[X] := C A * X^5 + q
  have h₁ : (C (-5*B) * X).natDegree = 1 := by
    rw [natDegree_C_mul (by positivity : -5*B ≠ 0), natDegree_X]
  have h₂ : q.natDegree = 1 := by rw [show q = _ from rfl, natDegree_add_C, h₁]
  have h₃ : (C A * X^5).natDegree = 5 := by simp [natDegree_C_mul hA.ne']
  have h₄ : q.natDegree < (C A * X^5).natDegree := by omega
  have hn : p ≠ 0 := ne_zero_of_natDegree_gt (show 0 < p.natDegree by
    rw [show p = _ from rfl, natDegree_add_eq_left_of_natDegree_lt h₄, h₃]
    decide)
  have hq : q.signVariations ≤ 1 := by
    have he : q.eraseLead = C (6*B*a) := by
      unfold q
      rw [eraseLead_add_of_natDegree_lt_left (by rw [natDegree_C, h₁]; decide),
        eraseLead_C_mul_X, zero_add]
    have h := q.signVariations_le_eraseLead_succ
    rwa [he, ← monomial_zero_left, signVariations_monomial] at h
  have hp : p.signVariations ≤ 2 := by
    have he : p.eraseLead = q := by
      unfold p
      rw [eraseLead_add_of_natDegree_lt_left h₄, eraseLead_C_mul_X_pow, zero_add]
    have h := p.signVariations_le_eraseLead_succ
    rw [he] at h
    omega
  have hsub : s ⊆ (p.roots.filter (0 < ·)).toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, Multiset.mem_filter, mem_roots hn, IsRoot.def]
    obtain ⟨hz₀,hz'⟩ := hs z hz
    refine ⟨?_, hz₀⟩
    simp only [p, q, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    linarith
  have hd := p.roots_countP_pos_le_signVariations
  rw [Multiset.countP_eq_card_filter] at hd
  exact (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _ |>.trans (hd.trans hp))

/-- Center the derivative, keeping its scale. -/
lemma centered {p : ℝ[X]} (hd : p.natDegree = 3) (hp : IsStrictlyMonotonePoly p) :
    ∃ A s a : ℝ, 0 < A ∧ 0 < a ∧ ∀ x, (derivative p).eval x = A * (x-s)^2 + a := by
  have hg : (derivative p).natDegree = 2 := by rw [natDegree_derivative, hd]
  let q := derivative p
  have hA : 0 < q.leadingCoeff := by
    by_contra! h
    obtain ⟨x, hx⟩ := ((q.tendsto_atBot_of_leadingCoeff_nonpos
      (natDegree_pos_iff_degree_pos.mp (by rw [show q.natDegree = 2 from hg]; decide)) h
      ).eventually_lt_atBot 0).exists
    exact (hp x).not_gt hx
  have hq : 0 < q.coeff 2 := by rwa [← show q.natDegree = 2 from hg, coeff_natDegree]
  have hev (x : ℝ) : q.eval x = q.coeff 0 + q.coeff 1*x + q.coeff 2*x^2 := by
    rw [eval_eq_sum_range, show q.natDegree = 2 from hg]
    norm_num [Finset.sum_range_succ]
  let s := -q.coeff 1 / (2*q.coeff 2)
  refine ⟨q.coeff 2, s, q.eval s, hq, hp s, fun x => ?_⟩
  change q.eval x = _
  rw [hev, hev]
  unfold s
  field_simp
  ring

def U (B s a x : ℝ) := B*(x-s)^2+a
def R (g : ℝ[X]) (A B s a r x : ℝ) :=
  (g.eval x - r) + (B/A) * ((x-s) / U B s a x ^ 3)
def Q (g : ℝ[X]) (A B s a r c x : ℝ) :=
  A*(g.eval x-r)^2 + c - 1 / U B s a x

variable {g : ℝ[X]} {A B s a r c : ℝ}

lemma Upos (hB : 0 < B) (ha : 0 < a) (x : ℝ) : 0 < U B s a x := by
  unfold U; positivity

lemma Ud (B s a x : ℝ) : HasDerivAt (U B s a) (2*B*(x-s)) x := by
  convert! (((((hasDerivAt_id' x).sub_const s).pow 2).const_mul B).add_const a) using 1
  norm_num
  ring

lemma Qd (hg : ∀ x, (derivative g).eval x = U B s a x)
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (r c x : ℝ) :
    HasDerivAt (Q g A B s a r c) (2*A*U B s a x*R g A B s a r x) x := by
  have hu := Upos (s := s) hB ha x
  have h := ((((g.hasDerivAt x).sub_const r).pow 2).const_mul A).add_const c
  convert! h.sub ((hasDerivAt_const x (1 : ℝ)).div (Ud B s a x) hu.ne') using 1
  rw [hg]
  norm_num [R]
  field_simp
  ring

lemma Rd (hg : ∀ x, (derivative g).eval x = U B s a x)
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (r x : ℝ) :
    HasDerivAt (R g A B s a r)
      ((A*U B s a x^5 - 5*B*U B s a x + 6*B*a)/(A*U B s a x^4)) x := by
  have hu := Upos (s := s) hB ha x
  have h := ((hasDerivAt_id' x).sub_const s).div ((Ud B s a x).pow 3)
    (show (U B s a ^ 3) x ≠ 0 from pow_ne_zero _ hu.ne')
  convert! ((g.hasDerivAt x).sub_const r).add (h.const_mul (B/A)) using 1
  rw [hg]
  norm_num
  field_simp
  unfold U
  ring

lemma same_side (hg : StrictMono g.eval)
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a)
    (t : Finset ℝ) (ht : ∀ z ∈ t, R g A B s a r z = 0) :
    (∀ z ∈ t, s ≤ z) ∨ (∀ z ∈ t, z ≤ s) := by
  rcases le_total (g.eval s) r with h | h
  · left
    intro z hz
    by_contra! hlt
    have hneg : R g A B s a r z < 0 :=
      add_neg (sub_neg.mpr ((hg hlt).trans_le h)) (mul_neg_of_pos_of_neg (div_pos hB hA)
        (div_neg_of_neg_of_pos (sub_neg.mpr hlt) (pow_pos (Upos hB ha _) _)))
    exact hneg.ne (ht z hz)
  · right
    intro z hz
    by_contra! hlt
    have hpos : 0 < R g A B s a r z :=
      add_pos (sub_pos.mpr (h.trans_lt (hg hlt))) (mul_pos (div_pos hB hA)
        (div_pos (sub_pos.mpr hlt) (pow_pos (Upos hB ha _) _)))
    exact hpos.ne' (ht z hz)

lemma R_count (hg : ∀ x, (derivative g).eval x = U B s a x)
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a)
    (t : Finset ℝ) (ht : ∀ z ∈ t, R g A B s a r z = 0) : t.card ≤ 3 := by
  have hm : StrictMono g.eval := strictMono_of_deriv_pos fun x => by
    rw [(g.hasDerivAt x).deriv, hg]; exact Upos hB ha x
  have hd := Rd hg hA hB ha r
  obtain ⟨v, hv, hv₀, hv'⟩ := rolle (f := R g A B s a r)
    (fun x => (hd x).differentiableAt) t ht
  have hvside : (∀ z ∈ v, s ≤ z) ∨ (∀ z ∈ v, z ≤ s) := by
    rcases same_side hm hA hB ha t ht with h | h
    · left
      intro z hz
      obtain ⟨x, hx, _, _, hz'⟩ := hv' z hz
      exact (h x hx).trans hz'.1.le
    · right
      intro z hz
      obtain ⟨_, _, y, hy, hz'⟩ := hv' z hz
      exact hz'.2.le.trans (h y hy)
  have inj : InjOn (U B s a) ↑v := by
    intro x hx y hy he
    unfold U at he
    have he' := mul_left_cancel₀ hB.ne' (add_right_cancel he)
    rcases hvside with h | h
    · exact sub_left_inj.mp ((pow_left_inj₀ (sub_nonneg.mpr (h _ hx))
        (sub_nonneg.mpr (h _ hy)) (by decide : 2 ≠ 0)).mp he')
    · have he'' : (s-x)^2 = (s-y)^2 := by linarith
      exact sub_right_inj.mp ((pow_left_inj₀ (sub_nonneg.mpr (h _ hx))
        (sub_nonneg.mpr (h _ hy)) (by decide : 2 ≠ 0)).mp he'')
  have hv₂ : (v.image (U B s a)).card ≤ 2 := by
    apply trinomial (a := a) hA hB
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have he := hv₀ x hx
    rw [(hd x).deriv, div_eq_zero_iff] at he
    have hu := Upos (s := s) hB ha x
    exact ⟨hu, he.resolve_right (by positivity)⟩
  rw [Finset.card_image_of_injOn inj] at hv₂
  omega


lemma finite_fixed {p : ℝ[X]} (hp : 1 < p.natDegree) :
    {x : ℝ | p.eval x = x}.Finite := by
  have hn : p-X ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hp)
  simpa [IsRoot.def, sub_eq_zero] using finite_setOfPred_isRoot hn

end Cubic

open Cubic

/-- The elementary upper bound counts distinct roots, including tangencies. -/
theorem cubic_comp_fixedPoints_le_five (f g : Polynomial ℝ)
    (df : f.natDegree = 3) (dg : g.natDegree = 3)
    (hf : IsStrictlyMonotonePoly f) (hg : IsStrictlyMonotonePoly g) :
    {x : ℝ | (f.comp g).eval x = x}.ncard ≤ 5 := by
  obtain ⟨A, r, c, hA, _, he⟩ := centered df hf
  obtain ⟨B, s, a, hB, ha, hu⟩ := centered dg hg
  change ∀ x, (derivative g).eval x = U B s a x at hu
  have hfin := finite_fixed (p := f.comp g) (by rw [natDegree_comp, df, dg]; decide)
  rw [Set.ncard_eq_toFinset_card _ hfin]
  let p := f.comp g - X
  obtain ⟨t, ht, ht₀, -⟩ := rolle p.differentiable hfin.toFinset (by
    intro x hx
    have hx' : (f.comp g).eval x = x := hfin.mem_toFinset.mp hx
    rw [show p = _ from rfl, eval_sub, eval_X, hx', sub_self])
  have hq (x : ℝ) (hx : x ∈ t) : Q g A B s a r c x = 0 := by
    have h := ht₀ x hx
    rw [(p.hasDerivAt x).deriv] at h
    simp only [p, derivative_sub, derivative_comp, derivative_X, eval_sub, eval_one,
      eval_mul, eval_comp, hu, he] at h
    rw [Q, sub_eq_zero, eq_div_iff (Upos hB ha x).ne', mul_comm]
    exact sub_eq_zero.mp h
  have qd := Qd hu hA hB ha r c
  obtain ⟨v, hv, hv₀, -⟩ := rolle (fun x => (qd x).differentiableAt) t hq
  have hr : v.card ≤ 3 := by
    apply R_count (r := r) hu hA hB ha
    intro x hx
    have h := hv₀ x hx
    rw [(qd x).deriv, mul_eq_zero] at h
    have hux := Upos (s := s) hB ha x
    exact h.resolve_left (by positivity)
  omega

#print axioms cubic_comp_fixedPoints_le_five


namespace Cubic

/-- A sign at the left sample and n distinct fixed points strictly to its right. -/
structure Samples (p : ℝ[X]) (x : ℝ) (positive : Bool) (n : ℕ) : Prop where
  sign : if positive then x < p.eval x else p.eval x < x
  roots : ∃ s : Finset ℝ, s.card = n ∧ ∀ y ∈ s, x < y ∧ p.eval y = y

namespace Samples
variable {p : ℝ[X]} {x : ℝ} {b : Bool} {n : ℕ}

lemma last (h : x < p.eval x) : Samples p x true 0 :=
  ⟨h, ∅, rfl, by simp⟩

lemma step (y : ℝ) (hxy : x < y)
    (h : if b then x < p.eval x else p.eval x < x)
    (tail : Samples p y (!b) n) : Samples p x b (n+1) := by
  let f (z : ℝ) := p.eval z - z
  have hc : Continuous f := p.continuous.sub continuous_id
  have hy := tail.sign
  have hroot : (0 : ℝ) ∈ f '' Ioo x y := by
    cases b
    · exact intermediate_value_Ioo hxy.le hc.continuousOn
        ⟨sub_neg.mpr h, sub_pos.mpr hy⟩
    · exact intermediate_value_Ioo' hxy.le hc.continuousOn
        ⟨sub_neg.mpr hy, sub_pos.mpr h⟩
  obtain ⟨z, hz, he⟩ := hroot
  obtain ⟨s, hs, hs'⟩ := tail.roots
  have hn : z ∉ s := fun hz' => hz.2.asymm (hs' z hz').1
  refine ⟨h, insert z s, by rw [Finset.card_insert_of_notMem hn, hs], ?_⟩
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | hw
  · exact ⟨hz.1, sub_eq_zero.mp he⟩
  · exact ⟨hxy.trans (hs' w hw).1, (hs' w hw).2⟩

lemma lower (hd : 1 < p.natDegree) (h : Samples p x b n) :
    n ≤ {z : ℝ | p.eval z = z}.ncard := by
  obtain ⟨s, hs, hs'⟩ := h.roots
  have hsub : (s : Set ℝ) ⊆ {z : ℝ | p.eval z = z} := fun z hz => (hs' z hz).2
  simpa [hs] using Set.ncard_le_ncard hsub (finite_fixed hd)

end Samples

def outer : ℝ[X] := X^3 + C (1/10)*X - C 1
def inner : ℝ[X] := X^3 + C (1/10)*X + C 1

lemma outer_degree : outer.natDegree = 3 := by
  unfold outer
  compute_degree!

lemma inner_degree : inner.natDegree = 3 := by
  unfold inner
  compute_degree!

lemma outer_strict : IsStrictlyMonotonePoly outer := by
  intro x
  norm_num [outer, derivative_pow]
  positivity

lemma inner_strict : IsStrictlyMonotonePoly inner := by
  intro x
  norm_num [inner, derivative_pow]
  positivity

lemma six_signs : Samples (outer.comp inner) (-11/10) false 5 := by
  refine Samples.step (-21/20) (by norm_num) ?_ ?_
  · norm_num [eval_comp, outer, inner]
  refine Samples.step (-1) (by norm_num) ?_ ?_
  · norm_num [eval_comp, outer, inner]
  refine Samples.step 0 (by norm_num) ?_ ?_
  · norm_num [eval_comp, outer, inner]
  refine Samples.step (1/4) (by norm_num) ?_ ?_
  · norm_num [eval_comp, outer, inner]
  refine Samples.step (1/2) (by norm_num) ?_ ?_
  · norm_num [eval_comp, outer, inner]
  exact Samples.last (by norm_num [eval_comp, outer, inner])

end Cubic

/-- Explicit extremizers with rational coefficients. -/
theorem cubic_example :
    outer.natDegree = 3 ∧ inner.natDegree = 3 ∧
    IsStrictlyMonotonePoly outer ∧ IsStrictlyMonotonePoly inner ∧
    {x : ℝ | (outer.comp inner).eval x = x}.ncard = 5 := by
  refine ⟨outer_degree, inner_degree, outer_strict, inner_strict, le_antisymm
    (cubic_comp_fixedPoints_le_five _ _ outer_degree inner_degree outer_strict inner_strict)
    (six_signs.lower ?_)⟩
  rw [natDegree_comp, outer_degree, inner_degree]
  decide

theorem cubic_comp_fixedPoints_attains_five :
    ∃ f g : Polynomial ℝ, f.natDegree = 3 ∧ g.natDegree = 3 ∧
      IsStrictlyMonotonePoly f ∧ IsStrictlyMonotonePoly g ∧
      {x : ℝ | (f.comp g).eval x = x}.ncard = 5 :=
  ⟨outer, inner, cubic_example⟩

#print axioms cubic_example
#print axioms cubic_comp_fixedPoints_attains_five

end
