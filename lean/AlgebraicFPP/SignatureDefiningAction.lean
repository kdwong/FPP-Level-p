import AlgebraicFPP.RestrictedDefiningColumns
import ClassicalFPP.SectionSixRealCompactCartan

/-! The differential of the defining orthogonal representation on the
compact group, expressed in an isotropic basis. -/

noncomputable section
open Langlands.HarishChandra
open Module LieAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule ClassicalFPP.SectionSix
open scoped TensorProduct Classical
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3072
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix
open CompactFactor TauCeti.Comodule Langlands.LinearAlgebraicGroups
attribute [local instance 100] LieRing.ofAssociativeRing

variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "φ" => signaturePairedComplexificationEquiv (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "A" => ℂ ⊗[ℝ] A₀

def HasSignatureAction : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
    (r : TauCeti.Comodule ℂ (A) V) (e : Basis (Idx) ℂ V),
    letI := r
    ∀ t : AlgebraicGroupLieAlgebra ℂ (A),
      LinearMap.toMatrix e e (lieAction (B := A) V t) = ((φ) (P.inclusion t)).val

/-- A compact group above the original one acts on the same space via
the given map of compact groups. -/
theorem HasSignatureAction.pull (h : HasSignatureAction P)
    {B₀ : Type} [CommRing B₀] [HopfAlgebra ℝ B₀]
    (P' : CartanPair B₀ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
    (r : (A) →ₐc[ℂ] (ℂ ⊗[ℝ] B₀)) (hi : ∀ t, P'.inclusion t = P.inclusion (coordinateTangentMap r t)) :
    HasSignatureAction P' := by
  obtain ⟨V,aV,mV,d,e,hd⟩ := h
  refine ⟨V,aV,mV,corestrictRationalComodule r.toCoalgHom d,e,?_⟩
  intro t
  rw [hi,← hd]
  apply congrArg (LinearMap.toMatrix e e)
  apply LinearMap.ext
  intro v
  change LinearMap.tensorComponent (tangentFunctional (ℂ ⊗[ℝ] B₀) t)
      ((corestrictRationalComodule r.toCoalgHom d).coact v) =
    LinearMap.tensorComponent (tangentFunctional (A) (coordinateTangentMap r t)) (d.coact v)
  rw [coordinateTangentMap_functional]
  exact corestrict_coactComponent r.toCoalgHom d (tangentFunctional (ℂ ⊗[ℝ] B₀) t) _

end ClassicalFPP.SectionSix
