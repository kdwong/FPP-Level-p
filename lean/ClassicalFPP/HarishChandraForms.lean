import ClassicalFPP.RationalCompactForms
import ClassicalFPP.CompactTypeExistence
import ClassicalFPP.RationalIsotypicEvaluation
import ClassicalFPP.HermitianComparison
import ClassicalFPP.IsotypicSums

noncomputable section

open WithConv
open scoped TensorProduct

namespace ClassicalFPP.HarishChandraAction.InvariantHermitianForm

open RationalComodule

variable {A₀ g₀ V K : Type*} [CommRing A₀] [HopfAlgebra ℝ A₀] [LieRing g₀]
  [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [LieAlgebra.IsSemisimple ℝ g₀]
  [AddCommGroup V] [Module ℂ V] [Group K]
  {P : CartanPair A₀ g₀} {X : HarishChandraAction P V} (H : X.InvariantHermitianForm)
  (ε : K →* WithConv ((ℂ ⊗[ℝ] A₀) →ₐ[ℂ] ℂ))
  (hε : SeparatingPointFamily fun k ↦ (ε k).ofConv)
  (κ : K → A₀ →ₐ[ℝ] ℝ) (hκ : ∀ k, (ε k).ofConv = complexPoint A₀ (κ k))

include hκ in
private theorem form_invariant (k : K) (v w : V) :
    H.toForm (atPoint (ε k).ofConv X.compactAction v)
      (atPoint (ε k).ofConv X.compactAction w) = H.toForm v w := by
  simpa only [hκ, actAtRealPoint, atPoint, TauCeti.Comodule.coactComponent] using
    H.property.2.1 (κ k) v w

include hε in
/-- Every nonzero invariant sesquilinear form on an irreducible Harish–Chandra module
has zero left radical. -/
theorem invariant_separatingLeft_of_irreducible (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hK : ∀ k v w, b (atPoint (ε k).ofConv X.compactAction v)
      (atPoint (ε k).ofConv X.compactAction w) = b v w)
    (hLie : ∀ (Y : g₀) v w, b (X.lieAction (1 ⊗ₜ[ℝ] Y) v) w +
      b v (X.lieAction (1 ⊗ₜ[ℝ] Y) w) = 0)
    (hX : X.IsIrreducible) (hne : b ≠ 0) : b.SeparatingLeft := by
  let := X.compactAction
  let R := LinearMap.ker b
  let ρ := (pointRepresentation X.compactAction).comp ε
  have hR (k : K) (v : V) (hv : v ∈ R) : atPoint (ε k).ofConv X.compactAction v ∈ R := by
    apply LinearMap.ext
    intro w
    have h := hK k v (ρ k⁻¹ w)
    change b (ρ k v) (ρ k (ρ k⁻¹ w)) = b v (ρ k⁻¹ w) at h
    rw [Representation.self_inv_apply] at h
    exact h.trans (DFunLike.congr_fun hv _)
  let S := subcomoduleOfSeparatingPoints (fun k ↦ (ε k).ofConv) hε X.compactAction R hR
  have hreal (Y : g₀) (v : V) (hv : v ∈ R) : X.lieAction (1 ⊗ₜ[ℝ] Y) v ∈ R := by
    apply LinearMap.ext
    intro w
    have h := hLie Y v w
    rw [DFunLike.congr_fun hv _, LinearMap.zero_apply, add_zero] at h
    simpa only [LinearMap.zero_apply] using h
  have hstable (Z : ℂ ⊗[ℝ] g₀) (v : V) (hv : v ∈ S) : X.lieAction Z v ∈ S := by
    change v ∈ R at hv
    change X.lieAction Z v ∈ R
    induction Z using TensorProduct.induction_on with
    | zero => simpa only [map_zero, LinearMap.zero_apply] using R.zero_mem
    | add Z T hZ hT => simpa only [map_add, LinearMap.add_apply] using R.add_mem hZ hT
    | tmul a Y =>
      rw [show a ⊗ₜ[ℝ] Y = a • ((1 : ℂ) ⊗ₜ[ℝ] Y) by
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, LinearMap.smul_apply]
      exact R.smul_mem a (hreal Y v hv)
  rcases hX.2 S hstable with hs | hs
  · intro v hv
    have hvS : v ∈ S := LinearMap.ext hv
    simpa only [hs, TauCeti.Subcomodule.mem_bot] using hvS
  · apply False.elim
    apply hne
    apply LinearMap.ext
    intro v
    have hv : v ∈ S := hs ▸ TauCeti.Subcomodule.mem_top v
    exact hv

include hε hκ in
/-- Every nonzero invariant Hermitian form on an irreducible Harish–Chandra module
is nondegenerate. -/
theorem nondegenerate_of_irreducible (hX : X.IsIrreducible) (hne : H.toForm ≠ 0) :
    H.Nondegenerate := by
  have hl := invariant_separatingLeft_of_irreducible ε hε H.toForm
    (form_invariant H ε κ hκ) H.property.2.2 hX hne
  exact ⟨hl, fun v hv ↦ hl v fun w ↦ H.property.1.eq_iff.mpr (hv w)⟩

variable [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]

include hε hκ in
/-- Full rational compact types have nondegenerate restrictions of a nondegenerate
invariant Harish–Chandra form. -/
theorem isotypic_nondegenerate (hc : ∀ a : ℂ ⊗[ℝ] A₀,
    Continuous fun k ↦ (ε k).ofConv a) (hH : H.Nondegenerate) (τ : CompactType A₀) :
    (H.toForm.domRestrict₁₂ (τ.isotypic X.compactAction)
      (τ.isotypic X.compactAction)).Nondegenerate :=
  τ.isotypic_nondegenerate_of_compactPoints X.compactAction ε hε hc H.toForm hH H.property.1
    (form_invariant H ε κ hκ)

include hε hκ in
/-- The first noncompact level includes full types, so its invariant restriction is nondegenerate. -/
theorem firstNoncompactLevel_nondegenerate
    (hc : ∀ a : ℂ ⊗[ℝ] A₀, Continuous fun k ↦ (ε k).ofConv a)
    (hH : H.Nondegenerate) (D : CompactWeightData P) :
    (H.toForm.domRestrict₁₂ (X.firstNoncompactLevel D)
      (X.firstNoncompactLevel D)).Nondegenerate :=
  CompactType.isotypic_sum_nondegenerate_of_compactPoints
    (fun σ ↦ ∃ τ, D.IsLowest X.compactAction τ ∧ (σ = τ ∨ D.IsNeighbor τ σ))
    X.compactAction ε hε hc H.toForm hH H.property.1 (form_invariant H ε κ hκ)

include hε hκ in
/-- A first noncompact level without opposite signs becomes positive after one real rescaling. -/
theorem firstNoncompactLevel_positive_after_rescaling [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hc : ∀ a : ℂ ⊗[ℝ] A₀, Continuous fun k ↦ (ε k).ofConv a)
    (hH : H.Nondegenerate) (D : CompactWeightData P)
    (hi : ¬ IndefiniteOn H.toForm (X.firstNoncompactLevel D)) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ v ∈ X.firstNoncompactLevel D, v ≠ 0 →
      0 < (((r : ℂ) • H.toForm) v v).re :=
  positive_after_real_rescaling_on H.toForm H.property.1 (X.firstNoncompactLevel D)
    (firstNoncompactLevel_nondegenerate H ε hε κ hκ hc hH D) hi

include hε hκ in
/-- Two nonzero invariant Hermitian forms on an irreducible admissible module
differ by a nonzero real scalar. -/
theorem exists_nonzero_real_scalar (G : X.InvariantHermitianForm)
    (hc : ∀ a : ℂ ⊗[ℝ] A₀, Continuous fun k ↦ (ε k).ofConv a)
    (hX : X.IsIrreducible) (hH : H.toForm ≠ 0) (hG : G.toForm ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ G.toForm = (r : ℂ) • H.toForm := by
  let := hX.1
  let := X.compactAction
  obtain ⟨τ, hτ⟩ := exists_occurring_compactType X.compactAction
  let := τ.action
  let S := τ.isotypic X.compactAction
  have hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A₀) :=
    fun a b h ↦ hε a b fun k ↦ h (ε k).ofConv
  let : Module.Finite ℂ S := τ.isotypic_finite X.compactAction hB X.admissible
  let : Nontrivial S := τ.isotypic_nontrivial_of_occurs X.compactAction hτ
  let δ := (pointRepresentation τ.action).comp ε
  let ξ := (pointRepresentation X.compactAction).comp ε
  let : Representation.IsIrreducible δ := restriction_irreducible ε hε τ.action τ.simple
  let : Representation.IsSemisimpleRepresentation ξ := restriction_semisimple ε hε
    (CompactHecke.isLinearlyReductive_of_compactPoints ε hc hε) X.compactAction
  have he : ClassicalFPP.isotypic δ ξ = S :=
    (restriction_isotypic ε hε τ.action X.compactAction).trans
      (τ.evaluation_range X.compactAction)
  obtain ⟨p, hp, hpinv, hpos⟩ := exists_positive_invariant_form_of_compactPoints ε hc τ.action
  obtain ⟨C, hC⟩ := exists_isCompl (isotypicSubrepresentation δ ξ)
  have htop : ClassicalFPP.isotypic δ ξ ⊔ C.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hC.sup_eq_top
  have horth (J : X.InvariantHermitianForm) (c : C.toSubmodule) (x : S) :
      J.toForm x.val c.val = 0 :=
    J.property.1.eq_iff.mpr (disjoint_isotypic_pairing_zero δ ξ p hp hpos hpinv J.toForm
      (form_invariant J ε κ hκ) C hC.disjoint.symm c x.val (he.symm ▸ x.property))
  obtain ⟨a, v, hv, hker⟩ := exists_sesquilinear_scalar_kernel
    (H.toForm.domRestrict₁₂ S S) (G.toForm.domRestrict₁₂ S S)
    (isotypic_nondegenerate H ε hε κ hκ hc
      (nondegenerate_of_irreducible H ε hε κ hκ hX hH) τ)
  let b := G.toForm - a • H.toForm
  have hrad (w : V) : b v.val w = 0 := by
    have hw : w ∈ ClassicalFPP.isotypic δ ξ ⊔ C.toSubmodule := by
      rw [htop]
      exact Submodule.mem_top
    obtain ⟨i, hi, c, hc, rfl⟩ := Submodule.mem_sup.mp hw
    change G.toForm v.val (i + c) - a * H.toForm v.val (i + c) = 0
    rw [map_add, map_add, horth G ⟨c, hc⟩ v, horth H ⟨c, hc⟩ v, add_zero, add_zero]
    exact sub_eq_zero.mpr (hker ⟨i, he ▸ hi⟩)
  have hzero : b = 0 := by
    by_contra hb
    apply hv
    apply Subtype.ext
    apply invariant_separatingLeft_of_irreducible ε hε b ?_ ?_ hX hb v.val hrad
    · intro k u w
      change G.toForm (atPoint (ε k).ofConv X.compactAction u)
          (atPoint (ε k).ofConv X.compactAction w) -
        a * H.toForm (atPoint (ε k).ofConv X.compactAction u)
          (atPoint (ε k).ofConv X.compactAction w) =
        G.toForm u w - a * H.toForm u w
      rw [form_invariant G ε κ hκ, form_invariant H ε κ hκ]
    · intro Y u w
      change (G.toForm (X.lieAction (1 ⊗ₜ[ℝ] Y) u) w -
          a * H.toForm (X.lieAction (1 ⊗ₜ[ℝ] Y) u) w) +
        (G.toForm u (X.lieAction (1 ⊗ₜ[ℝ] Y) w) -
          a * H.toForm u (X.lieAction (1 ⊗ₜ[ℝ] Y) w)) = 0
      rw [sub_add_sub_comm, ← mul_add, G.property.2.2, H.property.2.2, mul_zero, sub_self]
  have hcomplex : G.toForm = a • H.toForm := sub_eq_zero.mp hzero
  obtain ⟨r, hr⟩ := scalar_real_of_hermitian H.toForm G.toForm H.property.1 G.property.1 hH hcomplex
  refine ⟨r, ?_, hr ▸ hcomplex⟩
  intro hr0
  apply hG
  simp only [hr, hr0, Complex.ofReal_zero, zero_smul] at hcomplex
  exact hcomplex

end ClassicalFPP.HarishChandraAction.InvariantHermitianForm
