import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagRowActions
import ClassicalFPP.SectionSixRotationCoordinates

/-! Special orthogonal changes on the free axes fix the isotropic flag. -/




noncomputable section
open Matrix Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 295000
set_option maxRecDepth 3000
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrdinaryGrading
open SectionSix SectionSeven.Axes
attribute [local instance 100] LieRing.ofAssociativeRing

open RationalComodule OrthogonalReflection
namespace RowRotation
open SectionSeven.Axes.RealFrame Langlands.LinearAlgebraicGroups


variable {a b ε δ : ℕ} [Subsingleton (Fin ε)] [Subsingleton (Fin δ)]
  {A : Type} [CommRing A] [HopfAlgebra ℝ A]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsSemisimple ℝ (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  [IsKilling ℂ (ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b))]
  (P : CartanPair A (SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)))
  [ρP : P.pairCoordinates.Presentation]
local notation "Idx" => OrthogonalCompactIndex (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "L" => signatureMatrices (Fin ε) (Fin a) (Fin δ) (Fin b)

local notation "G" => ℂ ⊗[ℝ] SignatureRealLieAlgebra (Fin ε) (Fin a) (Fin δ) (Fin b)
local notation "κ" => killingForm ℂ (G)
variable (hθ : P.theta = signatureRealCartan (Fin ε) (Fin a) (Fin δ) (Fin b))
    {R : IntegralDatum}
    (f : RealFrame (CompactRowIndex (Fin ε) (Fin a)) (CompactRowIndex (Fin δ) (Fin b)) (R.c+R.d) R.c)




variable {P f}
namespace Actions
open IntegralDatum
variable (d : Actions P f) (K : ABPTV.CompactRealization A) (hr : P.AdjointDefinedOverReal)

include hθ hr in
theorem large_rotations {J : Type} [Fintype J] [DecidableEq J] (p : J ≃ Fin (R.c+R.d)) :
    HasRotations (d.first K) (R.extendedBasis.reindex p.symm)
      (fun k ↦ d.second K k = 1) := by
  intro M he hd
  obtain ⟨k,⟨hk,_⟩,hp⟩ :=
    lifted K p.toEmbedding d.top d.bot (independent_planes P hθ f hr).1 M he hd
  refine ⟨k,hk,fun i ↦ ?_⟩
  simp only [Basis.reindex_apply,Equiv.symm_symm]
  exact hp i

include hθ hr in
theorem small_rotations :
    HasRotations (d.second K) R.realVector
      (fun k ↦ d.first K k = 1 ∧ ∀ i, d.second K k (R.isotropicBasis i) =
        R.isotropicBasis i) := by
  let j : Fin R.f ↪ Fin R.c :=
    ⟨fun i ↦ R.realNumbering (R.realAxis i),fun i l h ↦ Sum.inr.inj (R.realNumbering.injective h)⟩
  intro M he hd
  obtain ⟨k,⟨hk,hw⟩,hp⟩ :=
    lifted K j d.bot d.top (independent_planes P hθ f hr).2 M he hd
  refine ⟨k,⟨hk,?_⟩,?_⟩
  · have hfix (i : Fin R.r ⊕ Fin R.r) :
        d.second K k (R.euclidean (.inl i)) = R.euclidean (.inl i) := by
      rw [← R.numbered]
      apply hw ⟨_,?_⟩
      rintro ⟨l,h⟩
      cases R.realNumbering.injective h
    intro i
    rw [← euclidean_pos,map_add,map_smul]
    exact congrArg₂ (· + ·) (hfix (.inl i)) (congrArg (Complex.I • ·) (hfix (.inr i)))
  intro i
  have eq (l : Fin R.f) : R.initialBasis (j l) = R.realVector l := R.initial_line l
  simpa only [eq] using hp i

#print axioms small_rotations
end Actions
end RowRotation
end ClassicalFPP.OrdinaryGrading
