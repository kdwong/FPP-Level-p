import SharedGK.LeviForms
import SharedGK.Inertia

/-! The signature inequalities on the intersection with the derived compact image. -/

noncomputable section
open CategoryTheory LieAlgebra Langlands.RealCoveringGroups Langlands.HarishChandra
open scoped TensorProduct
namespace ClassicalFPP.ABPTV

set_option autoImplicit false

/-- A finite rational source has finite-dimensional isotypic image in every
Harish–Chandra object. The source need not be simple. -/
theorem finite_isotypic {A g T : Type} [CommRing A] [Bialgebra ℂ A]
    [LieRing g] [LieAlgebra ℂ g] [AddCommGroup T] [Module ℂ T]
    [FiniteDimensional ℂ T] {P₀ : GKCoordinates A g} (R₀ : P₀.Presentation)
    (Y : HC.{0} R₀.pair) (e : TauCeti.Comodule ℂ A T) :
    FiniteDimensional ℂ (isotypic (R₀.action e) Y.obj.compactAction) := by
  obtain ⟨d, hd⟩ := R₀.exists_coaction Y.obj.isGK.1
  have h := (Y.obj.isHC_iff.mp Y.property).2.1
  rw [← hd] at h ⊢
  letI := e
  letI := d
  let _ := RationalComodule.finite_hom_finite_source d ((R₀.multiplicities_iff d).mp h) T e
  let _ := Module.Finite.equiv (R₀.homEquiv e d)
  exact Module.Finite.range _

variable {A₀ B g₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [CommRing B] [HopfAlgebra ℂ B]
  {P : CartanPair A₀ g₀} {D : CompactWeightData P} {Q : ProperThetaStableParabolic P B}
  [Algebra.FiniteType ℂ (ℂ ⊗[ℝ] A₀)] (C : BottomLayerCartan D Q)

local notation "H" => ambient P C.ambient_isLinearlyReductive
local notation "J" => levi Q C.levi_isLinearlyReductive
local notation "R" => ambientPresentation P C.ambient_isLinearlyReductive
local notation "L" => leviPresentation Q C.levi_isLinearlyReductive
local notation "F" => leviIdentity Q C.levi_isLinearlyReductive
local notation "A" => rightInduction Q C.ambient_isLinearlyReductive C.levi_isLinearlyReductive Q.degree


/-- With one choice of scalar, every indicated isotypic embedding gives
both inequalities already in the bottom-layer image. -/
def SignatureInclusion (Y : HC.{0} H) (W : HC.{0} J) (μ ξ : C.Weight) (image : Submodule ℂ Y.obj.V) : Prop :=
  ∀ (h : Y.obj.V →ₗ⋆[ℂ] Y.obj.V →ₗ[ℂ] ℂ) (b : W.obj.V →ₗ⋆[ℂ] W.obj.V →ₗ[ℂ] ℂ),
    JointForm (P := P) R (ambientJoint C Y) h → IsLeviForm C W.obj b →
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (τ : LeviCompactType B) (Δ : C.Weight),
      W.obj.toJointRepresentation.ContainsType ((L).action τ.action) →
      C.IsLeviHighestWeight τ (ξ + Δ) → C.compactDominant (μ + Δ) →
      (∃ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) ∧
        Y.obj.toJointRepresentation.ContainsType ((R).action σ.action)) ∧
      ∀ σ : CompactType A₀, D.IsHighestWeight σ (μ + Δ) →
        ∃ e : BottomLayerFormEmbedding b h c
          (isotypic ((L).action τ.action) W.obj.compactAction)
          (isotypic ((R).action σ.action) Y.obj.compactAction),
          (∀ v, (e.map v : Y.obj.V) ∈ image) ∧
          inertia ((c : ℂ) • b) (isotypic ((L).action τ.action) W.obj.compactAction) ≤
            inertia h (isotypic ((R).action σ.action) Y.obj.compactAction ⊓ image) ∧
          inertia h (isotypic ((R).action σ.action) Y.obj.compactAction ⊓ image) ≤
            inertia h (isotypic ((R).action σ.action) Y.obj.compactAction)

theorem SignatureComparison.inclusion (Y : HC.{0} H) (W : HC.{0} J)
    {μ ξ : C.Weight} {U : Submodule ℂ Y.obj.V}
    (h : SignatureComparison C Y W μ ξ U) :
    SignatureInclusion C Y W μ ξ U := by
  intro a b ha hb
  obtain ⟨c, hc, hτ⟩ := h a b ha hb
  refine ⟨c, hc, ?_⟩
  intro τ Δ ho ht hd
  obtain ⟨hσ, he⟩ := hτ τ Δ ho ht hd
  refine ⟨hσ, ?_⟩
  intro σ hw
  obtain ⟨e, hu⟩ := he σ hw
  let _ : FiniteDimensional ℂ (isotypic ((R).action σ.action) Y.obj.compactAction) :=
    finite_isotypic R Y σ.action
  exact ⟨e, hu, e.inertia_le U hu⟩

end ClassicalFPP.ABPTV
