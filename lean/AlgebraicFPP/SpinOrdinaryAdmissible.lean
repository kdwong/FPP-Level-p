import SharedGK.Modules.Basic
import AlgebraicFPP.Symplectic.ParameterCompactEquiv
import SharedGK.Subquotients.FiniteSources

/-! Finite compact multiplicities in normalized induction from an admissible coefficient. -/

noncomputable section
open LieAlgebra Langlands.RealCoveringGroups
open TauCeti.Comodule ClassicalFPP.RationalComodule ClassicalFPP.SectionFour
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.CartanPair

universe u
variable {A₀ B g₀ l : Type u} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀]
  [IsSemisimple ℝ g₀] [IsKilling ℂ (ℂ ⊗[ℝ] g₀)]
  [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]

variable (P : CartanPair A₀ g₀) [P.pairCoordinates.Presentation]
    (M : GKCoordinates B l) [M.Presentation]
    (N : OrdinaryInduction.NormalizedData P.pairCoordinates M)

variable (χ : PairCharacter N.parabolicData.parabolicPair)
  (Z : Representations.{u} M)


/-- Compact Frobenius reciprocity preserves admissibility. The coefficient need not
be finite dimensional, since the restricted test object is finite dimensional. -/
theorem ordinaryMember_admissible (he : P.AllParameterEvaluations M N)
    (hχ : (χ.value : B) = 1) (hZ : FiniteTypeMultiplicities Z.coaction) :
    FiniteTypeMultiplicities (P.ordinaryMember M N χ Z).coaction := by
  intro n c₀ _
  letI := c₀
  let E : ULift.{u} (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := ULift.moduleEquiv
  let c := transport c₀ E
  letI := c
  let a := transportHom c₀ E
  let X := P.ordinaryMember M N χ Z
  letI := X.coaction
  let pull : Hom ℂ (ℂ ⊗[ℝ] A₀) (Fin n → ℂ) X.V →ₗ[ℂ]
      Hom ℂ (ℂ ⊗[ℝ] A₀) (ULift.{u} (Fin n → ℂ)) X.V :=
    { toFun := fun f ↦ f.comp a
      map_add' := fun _ _ ↦ Hom.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ Hom.ext fun _ ↦ rfl }
  have hinj : Function.Injective pull := by
    intro f g h
    apply Hom.ext
    intro x
    obtain ⟨y, rfl⟩ := E.surjective x
    exact congrArg (fun z : Hom ℂ (ℂ ⊗[ℝ] A₀) (ULift.{u} (Fin n → ℂ)) X.V ↦ z y) h
  suffices Module.Finite ℂ (Hom ℂ (ℂ ⊗[ℝ] A₀) (ULift.{u} (Fin n → ℂ)) X.V) from by
    letI := this
    letI : AddCommGroup (Hom ℂ (ℂ ⊗[ℝ] A₀) (ULift.{u} (Fin n → ℂ)) X.V) :=
      Module.addCommMonoidToAddCommGroup ℂ
    exact Module.Finite.of_injective pull hinj
  letI d : TauCeti.Comodule ℂ B (ULift.{u} (Fin n → ℂ)) :=
    Corestrict N.parabolicData.compact.coordinate.toCoalgHom
  letI := Z.coaction
  letI : Module.Finite ℂ (Hom ℂ B (ULift.{u} (Fin n → ℂ)) Z.V) :=
    finite_hom_finite_source Z.coaction hZ _ d
  let e := N.parameterEvaluationFixedFibre P.preservesBracket χ Z c hχ
  have hb := N.parameterEvaluationFixedFibre_bijective P.preservesBracket χ Z c hχ (he χ Z c)
  exact Module.Finite.equiv (LinearEquiv.ofBijective e hb).symm

end ClassicalFPP.CartanPair
