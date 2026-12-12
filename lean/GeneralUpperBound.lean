import Mathlib

/-!
# Real fixed points of a list of monotone polynomials

The analytic input is proved here. We lift maps of the disk through the
polynomial one step at a time. Every lift still takes values in the basin,
which supplies both the uniform bound and the next lifting hypothesis.
-/

noncomputable section
open Polynomial Set Filter Topology Metric Function
open scoped ComplexConjugate

def Stade.IsStrictlyMonotonePoly (p : ℝ[X]) : Prop :=
  ∀ x : ℝ, 0 < (derivative p).eval x

def composeList : List ℝ[X] → ℝ[X]
  | [] => X
  | p :: ps => p.comp (composeList ps)

namespace Stade

def Basin (P : ℂ[X]) (a z : ℂ) : Prop :=
  Tendsto (fun n : ℕ => P.eval^[n] z) atTop (𝓝 a)

lemma basin_pre {P : ℂ[X]} {a z : ℂ} (hz : Basin P a (P.eval z)) : Basin P a z := by
  unfold Basin at *
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [iterate_succ_apply] using hz

lemma basin_ball {P : ℂ[X]} {a : ℂ} (ha : P.eval a = a)
    (hd : ‖(derivative P).eval a‖ < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ z ∈ ball a r, Basin P a z := by
  obtain ⟨q, hq, hq1⟩ := exists_between hd
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hq.le
  obtain ⟨r, hr, hu⟩ := mem_nhdsWithin_iff.mp
    ((P.hasDerivAt a).tendsto_slope.norm.eventually (gt_mem_nhds hq))
  have step : ∀ z ∈ ball a r, dist (P.eval z) a ≤ q * dist z a := by
    intro z hz
    by_cases h : z = a
    · simp [h, ha]
    have h' : ‖slope P.eval a z‖ < q := hu ⟨hz, h⟩
    rw [slope_def_field, norm_div, ha, ← dist_eq_norm, ← dist_eq_norm] at h'
    exact ((div_lt_iff₀ (dist_pos.mpr h)).mp h').le
  refine ⟨r, hr, fun z hz => ?_⟩
  have bound (n : ℕ) : dist (P.eval^[n] z) a ≤ q^n * dist z a := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : P.eval^[n] z ∈ ball a r := mem_ball.mpr <|
        lt_of_le_of_lt (ih.trans (mul_le_of_le_one_left dist_nonneg
          (pow_le_one₀ hq0 hq1.le))) (mem_ball.mp hz)
      rw [iterate_succ_apply', pow_succ', mul_assoc]
      exact (step _ hn).trans (mul_le_mul_of_nonneg_left ih hq0)
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) bound
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (dist z a))

lemma basin_bounded (P : ℂ[X]) (hg : 1 < P.natDegree) (a : ℂ) :
    ∃ R : ℝ, ∀ z, Basin P a z → ‖z‖ ≤ R := by
  have ho := isLittleO_cobounded_of_degree_lt
    (degree_lt_degree (p := (X : ℂ[X])) (q := P) (by simpa using hg))
  have b : Bornology.IsBounded {z : ℂ | ‖P.eval z‖ < ‖z‖} := by
    change {z : ℂ | ‖P.eval z‖ < ‖z‖}ᶜ ∈ Bornology.cobounded ℂ
    filter_upwards [ho.bound (show (0 : ℝ) < 1 by norm_num)] with z hz
    simpa using hz
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp b
  refine ⟨max M ‖a‖, fun z hz => ?_⟩
  by_contra! hh
  have h (n : ℕ) : ‖z‖ ≤ ‖P.eval^[n] z‖ := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [iterate_succ_apply']
      exact ih.trans (le_of_not_gt fun hlt =>
        (lt_of_le_of_lt (le_max_left _ _) hh).not_ge (ih.trans (hM _ hlt)))
  exact (lt_of_le_of_lt (le_max_right _ _) hh).not_ge
    (ge_of_tendsto hz.norm (Eventually.of_forall h))

lemma lift_disk (P : ℂ[X]) {a : ℂ} (ha : P.eval a = a)
    {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ} (hfa : f a = a)
    (hf : ∀ z ∈ ball a r, DifferentiableAt ℂ f z)
    (hreg : ∀ z ∈ ball a r, ∀ c, P.eval c = f z → (derivative P).eval c ≠ 0) :
    ∃ g : ℂ → ℂ, g a = a ∧ ∀ z ∈ ball a r, P.eval (g z) = f z ∧
      HasDerivAt g (deriv f z / (derivative P).eval (g z)) z := by
  classical
  let D := ball a r
  have hD : IsOpen D := isOpen_ball
  have haD : a ∈ D := mem_ball_self hr
  have := (convex_ball a r).contractibleSpace ⟨a, haD⟩
  have := hD.locallyPathConnectedSpace
  have hc : ContinuousOn f D := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  let F : C(D, ℂ) := ⟨D.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hc⟩
  obtain ⟨G, ⟨hGa, hG⟩, -⟩ := P.isCoveringMapOn_eval.existsUnique_continuousMap_lifts
    F (a₀ := ⟨a, haD⟩) (e₀ := a) (ha.trans hfa.symm) (by
      rintro z ⟨c, hc', he⟩
      exact hreg z z.2 c he hc')
  let g (z : ℂ) := if hz : z ∈ D then G ⟨z, hz⟩ else 0
  have hgr (z : D) : g z = G z := dif_pos z.2
  have hgc : ContinuousOn g D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (show D.domRestrict g = ⇑G from funext hgr).symm ▸ G.continuous
  have hgf (z : ℂ) (hz : z ∈ D) : P.eval (g z) = f z := by
    rw [show g z = G ⟨z,hz⟩ from hgr ⟨z,hz⟩]
    exact congrFun hG ⟨z, hz⟩
  refine ⟨g, (hgr ⟨a,haD⟩).trans hGa, fun z hz => ⟨hgf z hz, ?_⟩⟩
  have he : P.eval ∘ g =ᶠ[𝓝 z] f := (hD.eventually_mem hz).mono hgf
  exact (P.hasDerivAt (g z)).of_comp_left (hgc.continuousAt (hD.mem_nhds hz))
    (hf z hz).hasDerivAt (hreg z hz _ (hgf z hz)) he

/-- Fatou's critical value lemma for an attracting fixed point. -/
theorem fatou_attracting_lemma (P : ℂ[X]) (hg : 1 < P.natDegree) (a : ℂ)
    (ha : P.eval a = a) (hd : ‖(derivative P).eval a‖ < 1) :
    ∃ c, (derivative P).eval c = 0 ∧ Basin P a (P.eval c) := by
  obtain ⟨r, hr, hb⟩ := basin_ball ha hd
  obtain ⟨R, hR⟩ := basin_bounded P hg a
  by_contra! hn
  have hnz : (derivative P).eval a ≠ 0 := fun he =>
    hn a he (by rw [ha]; exact hb a (mem_ball_self hr))
  have lifts (n : ℕ) : ∃ f : ℂ → ℂ, f a = a ∧
      (∀ z ∈ ball a r, DifferentiableAt ℂ f z ∧ Basin P a (f z)) ∧
      deriv f a = ((derivative P).eval a)⁻¹ ^ n := by
    induction n with
    | zero =>
      exact ⟨id, rfl, fun z hz => ⟨differentiableAt_id, hb z hz⟩, by simp⟩
    | succ n ih =>
      obtain ⟨f, hf, hu, hd'⟩ := ih
      obtain ⟨g, hga, hgu⟩ := lift_disk P ha hr hf (fun z hz => (hu z hz).1)
        (fun z hz c he h => hn c h (he.symm ▸ (hu z hz).2))
      refine ⟨g, hga, fun z hz => ⟨(hgu z hz).2.differentiableAt,
        basin_pre (by rw [(hgu z hz).1]; exact (hu z hz).2)⟩, ?_⟩
      rw [(hgu a (mem_ball_self hr)).2.deriv, hga, hd', pow_succ, div_eq_mul_inv]
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (R / (r/2))
    (one_lt_inv₀ (norm_pos_iff.mpr hnz) |>.mpr hd)
  obtain ⟨f, -, hu, hf⟩ := lifts n
  have hsub := closedBall_subset_ball (x := a) (half_lt_self hr)
  have hdiff : DifferentiableOn ℂ f (ball a r) :=
    fun z hz => (hu z hz).1.differentiableWithinAt
  have hest := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr)
    (hdiff.diffContOnCl_ball hsub) (fun z hz =>
      hR _ (hu z (hsub (sphere_subset_closedBall hz))).2)
  rw [hf, norm_pow, norm_inv] at hest
  exact hn'.not_ge hest

#print axioms fatou_attracting_lemma


lemma positive_lead {q : ℝ[X]} (hp : ∀ x : ℝ, 0 < q.eval x) : 0 < q.leadingCoeff := by
  by_cases h : q.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h, leadingCoeff_C]
    have he := hp 0
    rwa [eq_C_of_natDegree_eq_zero h, eval_C] at he
  by_contra! he
  obtain ⟨x, hx⟩ := ((q.tendsto_atBot_of_leadingCoeff_nonpos
    (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)) he).eventually_lt_atBot 0).exists
  exact (hp x).not_gt hx

lemma degree_pos {p : ℝ[X]} (hp : IsStrictlyMonotonePoly p) : 0 < p.natDegree := by
  by_contra! h
  have hn := derivative_eq_zero.mpr (Nat.eq_zero_of_le_zero h)
  simpa [hn] using hp 0

theorem odd_degree_and_pos_leading_of_strictlyMonotone {p : ℝ[X]}
    (hp : IsStrictlyMonotonePoly p) : Odd p.natDegree ∧ 0 < p.leadingCoeff := by
  have h := positive_lead hp
  have hd := degree_pos hp
  constructor
  · rw [Nat.odd_iff]
    by_contra hn
    have ho : Odd (derivative p).natDegree := by rw [Nat.odd_iff, natDegree_derivative]; omega
    have hn' := positive_lead (q := (derivative p).comp (-X))
      (fun x => by simpa only [eval_comp, eval_neg, eval_X] using hp (-x))
    rw [comp_neg_X_leadingCoeff_eq, ho.neg_one_pow] at hn'
    linarith
  · rw [leadingCoeff_derivative] at h
    exact pos_of_mul_pos_left h (Nat.cast_nonneg _)

abbrev cx (p : ℝ[X]) := p.map Complex.ofRealHom

@[simp] lemma cx_eval (p : ℝ[X]) (x : ℝ) : (cx p).eval (x : ℂ) = ↑(p.eval x) :=
  eval_map_apply Complex.ofRealHom x

@[simp] lemma cx_deriv (p : ℝ[X]) : derivative (cx p) = cx (derivative p) :=
  derivative_map _ _

@[simp] lemma cx_degree (p : ℝ[X]) : (cx p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective (f := Complex.ofRealHom) Complex.ofReal_injective _

lemma cx_conj (p : ℝ[X]) (z : ℂ) : (cx p).eval (conj z) = conj ((cx p).eval z) := by
  have he : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
    ext x
    exact Complex.conj_ofReal x
  have h := eval_map_apply (p := cx p) (starRingEnd ℂ) z
  rwa [cx, Polynomial.map_map, he] at h

/-- A set of representatives suffices even when two conjugate critical
values coincide. Cardinalities count distinct points throughout. -/
def Covers (P : ℂ[X]) (s : Finset ℂ) : Prop :=
  ∀ z : ℂ, (derivative P).eval z = 0 → P.eval z ∈ s ∨ conj (P.eval z) ∈ s

lemma critical_pairs_factor {p : ℝ[X]} (hp : IsStrictlyMonotonePoly p) :
    ∃ s : Finset ℂ, Covers (cx p) s ∧ 2*s.card ≤ p.natDegree - 1 := by
  classical
  let q := cx (derivative p)
  have hn : q ≠ 0 := by
    intro he
    have h : q.eval (↑(0 : ℝ) : ℂ) ≠ 0 := by simp [q, (hp 0).ne']
    exact h (by simp [he])
  let t := q.roots.toFinset
  have ht (z : ℂ) : z ∈ t ↔ q.eval z = 0 := by
    rw [show t = _ from rfl, Multiset.mem_toFinset, mem_roots hn]; rfl
  let u := t.filter (fun z => 0 < z.im)
  have hconj (z : ℂ) (hz : z ∈ t) : conj z ∈ t := by
    rw [ht, show q = cx (derivative p) from rfl, cx_conj, (ht z).mp hz, map_zero]
  have hdis : Disjoint u (u.image conj) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz'
    have h := (Finset.mem_filter.mp hz).2
    rw [Complex.conj_im] at h
    linarith [(Finset.mem_filter.mp hy).2]
  have hs : u ∪ u.image conj ⊆ t := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact (Finset.mem_filter.mp hz).1
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      exact hconj y (Finset.mem_filter.mp hy).1
  have hcard := ((Finset.card_le_card hs).trans q.roots.toFinset_card_le).trans q.card_roots'
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (starRingEnd ℂ).injective,
    show q.natDegree = p.natDegree - 1 by simp [q, natDegree_derivative]] at hcard
  refine ⟨u.image (cx p).eval, ?_, by have := Finset.card_image_le (f := (cx p).eval) (s := u); omega⟩
  intro z hz
  rw [cx_deriv] at hz
  have ht' := (ht z).mpr hz
  rcases lt_trichotomy 0 z.im with h | h | h
  · exact .inl (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht', h⟩))
  · obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.mp (Complex.conj_eq_iff_im.mpr h.symm)
    simp [(hp x).ne'] at hz
  · right
    rw [← cx_conj]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hconj z ht', by simpa using h⟩)

def excess (ps : List ℝ[X]) := (ps.map (fun p => p.natDegree - 1)).sum

theorem critical_values_of_composition_conjugate_pairs (ps : List ℝ[X])
    (hp : ∀ p ∈ ps, IsStrictlyMonotonePoly p) :
    ∃ s : Finset ℂ, Covers (cx (composeList ps)) s ∧ 2*s.card ≤ excess ps := by
  classical
  induction ps with
  | nil => exact ⟨∅, by simp [Covers, composeList, cx], by simp⟩
  | cons p ps ih =>
    obtain ⟨s, hs, ns⟩ := critical_pairs_factor (hp p (by simp))
    obtain ⟨t, ht, nt⟩ := ih (fun q h => hp q (by simp [h]))
    let v := t.image (cx p).eval
    refine ⟨s ∪ v, ?_, ?_⟩
    · rw [composeList, show cx (p.comp (composeList ps)) =
        (cx p).comp (cx (composeList ps)) from Polynomial.map_comp _ _ _]
      intro z hz
      rw [derivative_comp, eval_mul, eval_comp, mul_eq_zero] at hz
      rw [eval_comp]
      rcases hz with h | h
      · rcases ht z h with h | h
        · exact .inl (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
        · rw [← cx_conj]
          exact .inr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
      · exact (hs _ h).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
    · have hv : v.card ≤ t.card := Finset.card_image_le
      have hu := Finset.card_union_le s v
      change 2 * _ ≤ p.natDegree - 1 + excess ps
      omega


lemma basin_conj {p : ℝ[X]} {a : ℝ} {z : ℂ}
    (h : Basin (cx p) a z) : Basin (cx p) a (conj z) := by
  have hc : Function.Commute ⇑(starRingEnd ℂ) (cx p).eval := fun x => (cx_conj p x).symm
  have ht := (Complex.continuous_conj.tendsto (a : ℂ)).comp h
  rw [Complex.conj_ofReal] at ht
  exact ht.congr (fun n => hc.iterate_right n z)

lemma strict_compose (ps : List ℝ[X]) (hp : ∀ p ∈ ps, IsStrictlyMonotonePoly p) :
    IsStrictlyMonotonePoly (composeList ps) := by
  induction ps with
  | nil => intro x; simp [composeList]
  | cons p ps ih =>
    intro x
    rw [composeList, derivative_comp, eval_mul, eval_comp]
    exact mul_pos (ih (fun q h => hp q (by simp [h])) x) (hp p (by simp) _)

lemma degree_compose (ps : List ℝ[X]) (hp : ∀ p ∈ ps, IsStrictlyMonotonePoly p)
    (hg : ∃ p ∈ ps, 3 ≤ p.natDegree) : 1 < (composeList ps).natDegree := by
  induction ps with
  | nil => simp at hg
  | cons p ps ih =>
    have ht : ∀ q ∈ ps, IsStrictlyMonotonePoly q := fun q h => hp q (by simp [h])
    rw [composeList, natDegree_comp]
    obtain ⟨q, hq, hq'⟩ := hg
    rcases List.mem_cons.mp hq with rfl | h
    · exact lt_of_lt_of_le (show 1 < q.natDegree by omega)
        (Nat.le_mul_of_pos_right _ (degree_pos (strict_compose ps ht)))
    · exact lt_of_lt_of_le (ih ht ⟨q,h,hq'⟩)
        (Nat.le_mul_of_pos_left _ (degree_pos (hp p (by simp))))

/-- The finite set of fixed points for a nonlinear polynomial. -/
def fixed (p : ℝ[X]) : Finset ℝ := (p-X).roots.toFinset

lemma mem_fixed {p : ℝ[X]} (hg : 1 < p.natDegree) (x : ℝ) :
    x ∈ fixed p ↔ p.eval x = x := by
  have hn : p - X ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hg)
  simp [fixed, mem_roots hn, IsRoot.def, sub_eq_zero]

def down (p : ℝ[X]) := (fixed p).filter (fun x => (derivative p).eval x < 1)

def FatouStatement : Prop := ∀ P : ℂ[X], 1 < P.natDegree → ∀ a : ℂ, P.eval a = a →
  ‖(derivative P).eval a‖ < 1 → ∃ c, (derivative P).eval c = 0 ∧ Basin P a (P.eval c)

lemma count_down (fatou : FatouStatement) {p : ℝ[X]} (hp : IsStrictlyMonotonePoly p) (hg : 1 < p.natDegree)
    {s : Finset ℂ} (hs : Covers (cx p) s) : (down p).card ≤ s.card := by
  have hit : ∀ x ∈ down p, ∃ z ∈ s, Basin (cx p) x z := by
    intro x hx
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hx
    have he := (mem_fixed hg x).mp hm
    obtain ⟨c, hc, hb⟩ := fatou (cx p) (by simpa using hg) x
      (by simp [he]) (by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp x)] using hd)
    rcases hs c hc with hz | hz
    · exact ⟨_, hz, hb⟩
    · exact ⟨_, hz, basin_conj hb⟩
  choose! f hf hf' using hit
  refine Finset.card_le_card_of_injOn f (fun x hx => hf x hx) ?_
  intro x hx y hy he
  have h := hf' x hx
  rw [he] at h
  exact Complex.ofReal_injective (tendsto_nhds_unique h (hf' y hy))

/-- At two up-crossings a further root intervenes. -/
lemma between_up {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : p.eval a = a) (hb : p.eval b = b)
    (hda : 1 < (derivative p).eval a) (hdb : 1 < (derivative p).eval b) :
    ∃ x ∈ Ioo a b, p.eval x = x := by
  let q := p - X
  have up (x : ℝ) (hx : 1 < (derivative p).eval x) :
      ∀ᶠ y in 𝓝[≠] x, 0 < slope q.eval x y :=
    (q.hasDerivAt x).tendsto_slope.eventually (lt_mem_nhds (by simpa [q, sub_pos] using hx))
  obtain ⟨u, hu, hp⟩ := ((show ∀ᶠ y in 𝓝[>] a, y ∈ Ioo a b from Ioo_mem_nhdsGT hab).and
    ((up a hda).filter_mono (nhdsGT_le_nhdsNE _))).exists
  obtain ⟨v, hv, hn⟩ := ((show ∀ᶠ y in 𝓝[<] b, y ∈ Ioo u b from Ioo_mem_nhdsLT hu.2).and
    ((up b hdb).filter_mono (nhdsLT_le_nhdsNE _))).exists
  rw [slope_def_field, show q.eval a = 0 by simp [q, ha], sub_zero] at hp
  rw [slope_def_field, show q.eval b = 0 by simp [q, hb], sub_zero] at hn
  have h1 := (div_pos_iff.mp hp).resolve_right (fun h => (sub_pos.mpr hu.1).not_gt h.2)
  have h2 := (div_pos_iff.mp hn).resolve_left (fun h => (sub_neg.mpr hv.2).not_gt h.2)
  obtain ⟨x, hx, he⟩ := intermediate_value_Ioo' hv.1.le q.continuous.continuousOn
    (show (0 : ℝ) ∈ Ioo (q.eval v) (q.eval u) from ⟨h2.1, h1.1⟩)
  exact ⟨x, ⟨hu.1.trans hx.1, hx.2.trans hv.2⟩, by simpa [q, sub_eq_zero] using he⟩

/-- Send each upward crossing except the last to its immediate successor
in the set of all roots. This successor must be a downward crossing. -/
theorem simple_roots_alternation_bound {p : ℝ[X]} (hg : 1 < p.natDegree)
    (hs : ∀ x, p.eval x = x → (derivative p).eval x ≠ 1) :
    (fixed p).card ≤ 2 * (down p).card + 1 := by
  let u := (fixed p).filter (fun x => ¬(derivative p).eval x < 1)
  have split : (down p).card + u.card = (fixed p).card :=
    Finset.card_filter_add_card_filter_not _
  have up (x : ℝ) (hx : x ∈ u) : x ∈ fixed p ∧ 1 < (derivative p).eval x := by
    obtain ⟨h, h'⟩ := Finset.mem_filter.mp hx
    exact ⟨h, lt_of_le_of_ne (le_of_not_gt h') (hs x ((mem_fixed hg _).mp h)).symm⟩
  rcases u.eq_empty_or_nonempty with h | h
  · rw [h, Finset.card_empty] at split; omega
  let m := u.max' h
  have hm : m ∈ u := u.max'_mem h
  have next : ∀ x ∈ u.erase m, ∃ y ∈ down p, x < y ∧
      ∀ z ∈ fixed p, x < z → y ≤ z := by
    intro x hx
    obtain ⟨hne, hu⟩ := Finset.mem_erase.mp hx
    have hxm : x < m := lt_of_le_of_ne (u.le_max' x hu) hne
    let t := (fixed p).filter (x < ·)
    have ht : t.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨(up m hm).1, hxm⟩⟩
    let y := t.min' ht
    obtain ⟨hy, hxy⟩ := Finset.mem_filter.mp (show y ∈ t from t.min'_mem ht)
    have hl : ∀ z ∈ fixed p, x < z → y ≤ z :=
      fun z hz h => t.min'_le z (Finset.mem_filter.mpr ⟨hz,h⟩)
    refine ⟨y, Finset.mem_filter.mpr ⟨hy, ?_⟩, hxy, hl⟩
    by_contra hn
    obtain ⟨z, hz, he⟩ := between_up hxy ((mem_fixed hg _).mp (up x hu).1)
      ((mem_fixed hg _).mp hy) (up x hu).2 (up y (Finset.mem_filter.mpr ⟨hy,hn⟩)).2
    exact hz.2.not_ge (hl z ((mem_fixed hg _).mpr he) hz.1)
  choose! f hf hlt hmin using next
  have hh : (u.erase m).card ≤ (down p).card := by
    refine Finset.card_le_card_of_injOn f (fun x hx => hf x hx) ?_
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact ((hlt y hy).not_ge (he ▸ hmin x hx y (up y (Finset.mem_erase.mp hy).2).1 h)).elim
    · exact h
    · exact ((hlt x hx).not_ge (he.symm ▸ hmin y hy x (up x (Finset.mem_erase.mp hx).2).1 h)).elim
  rw [Finset.card_erase_of_mem hm] at hh
  omega


lemma separate (s : Finset ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ s, ∀ y ∈ s, x < y → x + d < y - d := by
  have h : ∀ᶠ d in 𝓝 (0 : ℝ), ∀ x ∈ s, ∀ y ∈ s, x < y → x+d < y-d := by
    refine (s.eventually_all).mpr fun x _ => (s.eventually_all).mpr fun y _ => ?_
    by_cases h : x < y
    · filter_upwards [gt_mem_nhds (show (0 : ℝ) < (y-x)/2 by linarith)] with d hd
      intro; linarith
    · exact Eventually.of_forall fun _ h' => (h h').elim
  exact ((show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

def Simple (p : ℝ[X]) := ∀ x, p.eval x = x → (derivative p).eval x ≠ 1

lemma simple_shift {p : ℝ[X]} (hg : 1 < p.natDegree) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Simple (p + C t) ∧ Simple (p + C (-t)) := by
  let q := p - X
  have hn : derivative q ≠ 0 := by
    rw [Ne, derivative_eq_zero, show q.natDegree = p.natDegree from
      natDegree_sub_eq_left_of_natDegree_lt (by simpa using hg)]
    omega
  let s := (derivative q).roots.toFinset
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ s, |q.eval x| ≠ t := by
    refine s.eventually_all.mpr fun x _ => ?_
    rcases (abs_nonneg (q.eval x)).eq_or_lt with h | h
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact h.symm.trans_ne (ne_of_lt ht)
    · filter_upwards [Ioo_mem_nhdsGT h] with t ht
      exact ht.2.ne'
  filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
  have aux (u : ℝ) (hu : |u| = t) : Simple (p + C u) := by
    intro x hx hd
    simp only [eval_add, eval_C] at hx
    simp only [derivative_add, derivative_C, add_zero] at hd
    have hx' : x ∈ s := Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (by
      simp [q, IsRoot.def, hd]))
    exact ht x hx' (by rw [show q.eval x = -u by simp only [q, eval_sub, eval_X]; linarith,
      abs_neg, hu])
  exact ⟨aux t (abs_of_pos ht0), aux (-t) (by rw [abs_neg, abs_of_pos ht0])⟩

/-- Two points, one on either side of each original root, can be injected
into the union of the two new root sets. -/
lemma two_sides {s t : Finset ℝ} {d : ℝ}
    (hd : ∀ x ∈ s, ∀ y ∈ s, x < y → x+d < y-d)
    (hl : ∀ x ∈ s, ∃ z ∈ t, x-d < z ∧ z < x)
    (hr : ∀ x ∈ s, ∃ z ∈ t, x < z ∧ z < x+d) :
    2 * s.card ≤ t.card := by
  choose! l hlt hl₁ hl₂ using hl
  choose! r hrt hr₁ hr₂ using hr
  have sep (x : ℝ) (hx : x ∈ s) : l x < r x := (hl₂ x hx).trans (hr₁ x hx)
  have dis (x y : ℝ) (hx : x ∈ s) (hy : y ∈ s) (h : x < y) : r x < l y :=
    (hr₂ x hx).trans ((hd x hx y hy h).trans (hl₁ y hy))
  have inj (f : ℝ → ℝ) (hf : ∀ x ∈ s, l x ≤ f x ∧ f x ≤ r x) :
      InjOn f ↑s := by
    have sm : StrictMonoOn f ↑s :=
      fun x hx y hy h => lt_of_le_of_lt (hf x hx).2
        ((dis x y hx hy h).trans_le (hf y hy).1)
    exact sm.injOn
  have hdis : Disjoint (s.image l) (s.image r) := by
    rw [Finset.disjoint_left]
    intro z hl hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hr
    rcases lt_or_ge y x with h | h
    · exact (dis y x hy hx h).ne he
    · linarith [hl₂ x hx, hr₁ y hy]
  have hs : s.image l ∪ s.image r ⊆ t := by
    rw [Finset.union_subset_iff]
    exact ⟨Finset.image_subset_iff.mpr hlt, Finset.image_subset_iff.mpr hrt⟩
  have hh := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injOn (inj l (fun x hx => ⟨le_rfl, (sep x hx).le⟩)),
    Finset.card_image_of_injOn (inj r (fun x hx => ⟨(sep x hx).le, le_rfl⟩))] at hh
  omega

/-- Use the IVT for |p(x) - x|. This deals uniformly with even and odd
multiplicities. The two shifts can be taken arbitrarily small. -/
theorem perturbation_reduces_multiple_to_simple {p : ℝ[X]} (hg : 1 < p.natDegree) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Simple (p + C t) ∧ Simple (p + C (-t)) ∧
      2 * (fixed p).card ≤ (fixed (p + C t)).card + (fixed (p + C (-t))).card := by
  obtain ⟨d, hd, hsep⟩ := separate (fixed p)
  let f (x : ℝ) := |p.eval x - x|
  have cont : Continuous f := (p.continuous.sub continuous_id).abs
  have clear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ fixed p, t < f (x-d) ∧ t < f (x+d) := by
    refine (fixed p).eventually_all.mpr fun x hx => ?_
    have aux (y : ℝ) (hy : y ≠ x) (h1 : x-d ≤ y) (h2 : y ≤ x+d) : 0 < f y := by
      apply abs_pos.mpr
      intro he
      have hm := (mem_fixed hg y).mpr (sub_eq_zero.mp he)
      rcases lt_or_gt_of_ne hy with h | h
      · linarith [hsep y hm x hx h]
      · linarith [hsep x hx y hm h]
    exact (eventually_lt_nhds (aux (x-d) (by linarith) le_rfl (by linarith))).and
      (eventually_lt_nhds (aux (x+d) (by linarith) (by linarith) le_rfl))
  filter_upwards [simple_shift hg, clear.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hs ht ht0
  refine ⟨hs.1, hs.2, le_trans ?_ (Finset.card_union_le _ _)⟩
  have ht' : 0 < t := ht0
  have hzero (x : ℝ) (hx : x ∈ fixed p) : f x = 0 := by simp [f, (mem_fixed hg x).mp hx]
  have hit (y : ℝ) (hy : f y = t) :
      y ∈ fixed (p + C t) ∪ fixed (p + C (-t)) := by
    rw [Finset.mem_union, mem_fixed (by simpa only [natDegree_add_C] using hg : 1 < (p + C t).natDegree),
      mem_fixed (by simpa only [natDegree_add_C] using hg : 1 < (p + C (-t)).natDegree), eval_add, eval_C,
      eval_add, eval_C]
    rcases le_total (p.eval y - y) 0 with h | h
    · left; rw [show f y = _ from abs_of_nonpos h] at hy; linarith
    · right; rw [show f y = _ from abs_of_nonneg h] at hy; linarith
  apply two_sides hsep
  · intro x hx
    obtain ⟨z, hz, he⟩ := intermediate_value_Ioo' (show x-d ≤ x by linarith)
      cont.continuousOn (show t ∈ Ioo (f x) (f (x-d)) from
        ⟨by rwa [hzero x hx], (ht x hx).1⟩)
    exact ⟨z, hit z he, hz⟩
  · intro x hx
    obtain ⟨z, hz, he⟩ := intermediate_value_Ioo (show x ≤ x+d by linarith)
      cont.continuousOn (show t ∈ Ioo (f x) (f (x+d)) from
        ⟨by rwa [hzero x hx], (ht x hx).2⟩)
    exact ⟨z, hit z he, hz⟩


lemma shift_count (fatou : FatouStatement) {p : ℝ[X]} (hp : IsStrictlyMonotonePoly p)
    (hg : 1 < p.natDegree) {s : Finset ℂ} (hs : Covers (cx p) s)
    (t : ℝ) (ht : Simple (p + C t)) :
    (fixed (p + C t)).card ≤ 2*s.card + 1 := by
  classical
  have hp' : IsStrictlyMonotonePoly (p + C t) := fun x => by simpa using hp x
  have hg' : 1 < (p + C t).natDegree := by rwa [natDegree_add_C]
  have hs' : Covers (cx (p + C t)) (s.image (fun z => z + (t : ℂ))) := by
    intro z hz
    rw [cx_deriv, derivative_add, derivative_C, add_zero, ← cx_deriv] at hz
    rw [cx, Polynomial.map_add, Polynomial.map_C, eval_add, eval_C,
      Complex.ofRealHom_eq_coe, map_add, Complex.conj_ofReal]
    exact (hs z hz).imp (Finset.mem_image_of_mem (fun w => w + (t : ℂ)))
      (Finset.mem_image_of_mem (fun w => w + (t : ℂ)))
  have hc := (count_down fatou hp' hg' hs').trans Finset.card_image_le
  exact (simple_roots_alternation_bound hg' ht).trans (by omega)

theorem general_upper_bound_of_fatou_attracting_lemma (fatou : FatouStatement)
    (ps : List ℝ[X]) (hp : ∀ p ∈ ps, IsStrictlyMonotonePoly p)
    (hg : ∃ p ∈ ps, 3 ≤ p.natDegree) :
    {x : ℝ | (composeList ps).eval x = x}.Finite ∧
    {x : ℝ | (composeList ps).eval x = x}.ncard ≤ 1 + (ps.map (fun p => p.natDegree - 1)).sum := by
  have hd := degree_compose ps hp hg
  have he : {x : ℝ | (composeList ps).eval x = x} = ↑(fixed (composeList ps)) :=
    Set.ext fun x => (mem_fixed hd x).symm
  rw [he, Set.ncard_coe_finset]
  refine ⟨Finset.finite_toSet _, ?_⟩
  obtain ⟨s, hs, hcard⟩ := critical_values_of_composition_conjugate_pairs ps hp
  obtain ⟨t, ht, ht', hc⟩ := (perturbation_reduces_multiple_to_simple hd).exists
  have h := shift_count fatou (strict_compose ps hp) hd hs
  have h₁ := h t ht
  have h₂ := h (-t) ht'
  unfold excess at hcard
  omega

end Stade

open Stade

/-- Sharp upper bound in written (outermost-first) order. -/
theorem general_upper_bound (ps : List (Polynomial ℝ))
    (hp : ∀ p ∈ ps, IsStrictlyMonotonePoly p)
    (hg : ∃ p ∈ ps, 3 ≤ p.natDegree) :
    {x : ℝ | (composeList ps).eval x = x}.ncard ≤
      1 + (ps.map (fun p => p.natDegree - 1)).sum :=
  (Stade.general_upper_bound_of_fatou_attracting_lemma Stade.fatou_attracting_lemma ps hp hg).2

theorem finite_fixed_points (ps : List (Polynomial ℝ))
    (hp : ∀ p ∈ ps, IsStrictlyMonotonePoly p)
    (hg : ∃ p ∈ ps, 3 ≤ p.natDegree) :
    {x : ℝ | (composeList ps).eval x = x}.Finite :=
  (Stade.general_upper_bound_of_fatou_attracting_lemma Stade.fatou_attracting_lemma ps hp hg).1

/-- In particular a length-k cubic composition has at most 2k+1 fixed points. -/
theorem uniform_degree_upper_bound (ps : List ℝ[X]) (hps : ps ≠ []) {d : ℕ} (hd : 3 ≤ d)
    (hp : ∀ p ∈ ps, IsStrictlyMonotonePoly p) (hdeg : ∀ p ∈ ps, p.natDegree = d) :
    {x : ℝ | (composeList ps).eval x = x}.ncard ≤ 1 + ps.length * (d-1) := by
  obtain ⟨p, hmem⟩ := List.exists_mem_of_ne_nil ps hps
  have h := general_upper_bound ps hp ⟨p, hmem, by rw [hdeg p hmem]; exact hd⟩
  have he : ps.map (fun p => p.natDegree - 1) = ps.map (fun _ => d-1) :=
    List.map_congr_left fun q hq => by rw [hdeg q hq]
  simpa [he, List.sum_replicate, nsmul_eq_mul] using h

theorem two_factor_upper_bound {f g : ℝ[X]} {d : ℕ} (hd : 3 ≤ d)
    (df : f.natDegree = d) (dg : g.natDegree = d)
    (hf : IsStrictlyMonotonePoly f) (hg : IsStrictlyMonotonePoly g) :
    {x : ℝ | (f.comp g).eval x = x}.ncard ≤ 2*d-1 := by
  have h := uniform_degree_upper_bound [f,g] (by simp) hd
    (by simp [hf,hg]) (by simp [df,dg])
  simp only [composeList, comp_X, List.length_cons, List.length_nil] at h
  omega

#print axioms Stade.odd_degree_and_pos_leading_of_strictlyMonotone
#print axioms Stade.critical_values_of_composition_conjugate_pairs
#print axioms Stade.simple_roots_alternation_bound
#print axioms Stade.perturbation_reduces_multiple_to_simple
#print axioms Stade.general_upper_bound_of_fatou_attracting_lemma
#print axioms general_upper_bound
#print axioms finite_fixed_points
#print axioms uniform_degree_upper_bound
#print axioms two_factor_upper_bound

end
