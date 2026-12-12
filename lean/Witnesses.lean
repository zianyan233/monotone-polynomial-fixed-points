import Mathlib

/-!
# Explicit rational witnesses

All sign comparisons are between exact rational numbers cast to ℝ.
The two factors are listed in outer-to-inner order. This file checks the
lower bounds independently of the general theorem.
-/

noncomputable section
open Polynomial Set

def Witness.IsStrictlyMonotonePoly (p : ℝ[X]) : Prop :=
  ∀ x : ℝ, 0 < (derivative p).eval x

namespace Witness

lemma finite_fixed {p : ℝ[X]} (hp : 1 < p.natDegree) :
    {x : ℝ | p.eval x = x}.Finite := by
  have hn : p-X ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hp)
  simpa [IsRoot.def, sub_eq_zero] using finite_setOfPred_isRoot hn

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


set_option maxHeartbeats 2000000

namespace CubicQuintic

def f : ℝ[X] :=
  C (1/2) * X^3 + C (1/2) * X

lemma f_degree : f.natDegree = 3 := by
  unfold f
  compute_degree!

lemma f_strict : IsStrictlyMonotonePoly f := by
  intro x
  have he : (derivative f).eval x = 3/2 * x^2 + 1/2 := by
    norm_num [f, derivative_pow]
    ring
  rw [he]
  positivity

def g : ℝ[X] :=
  C (1/3) * X^5 - C (1) * X^3 + C (5/3) * X

lemma g_degree : g.natDegree = 5 := by
  unfold g
  compute_degree!

lemma g_strict : IsStrictlyMonotonePoly g := by
  intro x
  have he : (derivative g).eval x = 5/3 * (x^2 - 9/10)^2 + 19/60 := by
    norm_num [g, derivative_pow]
    ring
  rw [he]
  positivity

lemma signs : Samples (f.comp g) (-2) false 7 := by
  refine Samples.step (-7/6) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (-2/3) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (-1/6) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (1/6) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (2/3) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (7/6) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (2) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  exact Samples.last (by norm_num [eval_comp, f, g])

theorem example_bound :
    f.natDegree = 3 ∧ g.natDegree = 5 ∧ IsStrictlyMonotonePoly f ∧
    IsStrictlyMonotonePoly g ∧ 7 ≤ {x : ℝ | (f.comp g).eval x = x}.ncard := by
  refine ⟨f_degree, g_degree, f_strict, g_strict, signs.lower ?_⟩
  rw [natDegree_comp, f_degree, g_degree]
  decide

end CubicQuintic

namespace Quintic

def f : ℝ[X] :=
  C (10/3) * X^5 - C (10/3) * X^3 + C (5/3) * X
    + C (1/3)

lemma f_degree : f.natDegree = 5 := by
  unfold f
  compute_degree!

lemma f_strict : IsStrictlyMonotonePoly f := by
  intro x
  have he : (derivative f).eval x = 50/3 * (x^2 - 3/10)^2 + 1/6 := by
    norm_num [f, derivative_pow]
    ring
  rw [he]
  positivity

def g : ℝ[X] :=
  C (10/3) * X^5 - C (10/3) * X^3 + C (5/3) * X
    - C (1/3)

lemma g_degree : g.natDegree = 5 := by
  unfold g
  compute_degree!

lemma g_strict : IsStrictlyMonotonePoly g := by
  intro x
  have he : (derivative g).eval x = 50/3 * (x^2 - 3/10)^2 + 1/6 := by
    norm_num [g, derivative_pow]
    ring
  rw [he]
  positivity

lemma signs : Samples (f.comp g) (-2) false 9 := by
  refine Samples.step (-32/53) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (-23/53) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (-14/53) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (-1/53) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (19/53) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (38/53) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (43/53) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (46/53) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (2) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  exact Samples.last (by norm_num [eval_comp, f, g])

theorem example_bound :
    f.natDegree = 5 ∧ g.natDegree = 5 ∧ IsStrictlyMonotonePoly f ∧
    IsStrictlyMonotonePoly g ∧ 9 ≤ {x : ℝ | (f.comp g).eval x = x}.ncard := by
  refine ⟨f_degree, g_degree, f_strict, g_strict, signs.lower ?_⟩
  rw [natDegree_comp, f_degree, g_degree]
  decide

end Quintic

namespace Septic

def f : ℝ[X] :=
  C (12/7) * X^7 - C (1/4) * X^6 - C (1533/320) * X^5
    + C (3/4) * X^4 + C (127/32) * X^3 - C (3/4) * X^2
    + C (91/1600) * X + C (8/15)

lemma f_degree : f.natDegree = 7 := by
  unfold f
  compute_degree!

lemma f_strict : IsStrictlyMonotonePoly f := by
  intro x
  have he : (derivative f).eval x = 12 * (x^2-1)^2 * (x-1/16)^2 + 1/100 := by
    norm_num [f, derivative_pow]
    ring
  rw [he]
  positivity

def g : ℝ[X] :=
  C (12/7) * X^7 + C (1/4) * X^6 - C (1533/320) * X^5
    - C (3/4) * X^4 + C (127/32) * X^3 + C (3/4) * X^2
    + C (91/1600) * X - C (8/15)

lemma g_degree : g.natDegree = 7 := by
  unfold g
  compute_degree!

lemma g_strict : IsStrictlyMonotonePoly g := by
  intro x
  have he : (derivative g).eval x = 12 * (x^2-1)^2 * (x+1/16)^2 + 1/100 := by
    norm_num [g, derivative_pow]
    ring
  rw [he]
  positivity

lemma signs : Samples (f.comp g) (-2) false 13 := by
  refine Samples.step (-22/21) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (-19/21) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (-16/21) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (-4/7) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (-2/7) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (1/7) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (3/7) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (13/21) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (6/7) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (23/21) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (25/21) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (26/21) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  refine Samples.step (2) (by norm_num) ?_ ?_
  · norm_num [eval_comp, f, g]
  exact Samples.last (by norm_num [eval_comp, f, g])

theorem example_bound :
    f.natDegree = 7 ∧ g.natDegree = 7 ∧ IsStrictlyMonotonePoly f ∧
    IsStrictlyMonotonePoly g ∧ 13 ≤ {x : ℝ | (f.comp g).eval x = x}.ncard := by
  refine ⟨f_degree, g_degree, f_strict, g_strict, signs.lower ?_⟩
  rw [natDegree_comp, f_degree, g_degree]
  decide

end Septic

end Witness

open Witness

theorem N_3_5_ge_7 :
    ∃ f g : Polynomial ℝ, f.natDegree = 3 ∧ g.natDegree = 5 ∧
      IsStrictlyMonotonePoly f ∧ IsStrictlyMonotonePoly g ∧
      7 ≤ {x : ℝ | (f.comp g).eval x = x}.ncard :=
  ⟨CubicQuintic.f, CubicQuintic.g, CubicQuintic.example_bound⟩

#print axioms CubicQuintic.example_bound
#print axioms N_3_5_ge_7

theorem N_5_5_ge_9 :
    ∃ f g : Polynomial ℝ, f.natDegree = 5 ∧ g.natDegree = 5 ∧
      IsStrictlyMonotonePoly f ∧ IsStrictlyMonotonePoly g ∧
      9 ≤ {x : ℝ | (f.comp g).eval x = x}.ncard :=
  ⟨Quintic.f, Quintic.g, Quintic.example_bound⟩

#print axioms Quintic.example_bound
#print axioms N_5_5_ge_9

theorem N_7_7_ge_13 :
    ∃ f g : Polynomial ℝ, f.natDegree = 7 ∧ g.natDegree = 7 ∧
      IsStrictlyMonotonePoly f ∧ IsStrictlyMonotonePoly g ∧
      13 ≤ {x : ℝ | (f.comp g).eval x = x}.ncard :=
  ⟨Septic.f, Septic.g, Septic.example_bound⟩

#print axioms Septic.example_bound
#print axioms N_7_7_ge_13


end
