import AlgebraicFPP.PlaneReflection
import AlgebraicFPP.AxisNormalizer
import ClassicalFPP.SectionSixOriginalFullBasis
import ClassicalFPP.SectionSixRealCompactCartan

/-! The full Cartan and the action of a change of plane orientation. -/

noncomputable section
open Matrix Module LieAlgebra LieModule Langlands.RealCoveringGroups
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3200
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.OrthogonalReflection
open SectionSix
attribute [local instance 100] LieRing.ofAssociativeRing

variable (E I F K : Type) [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [Fintype F] [DecidableEq F] [Fintype K] [DecidableEq K]

local notation "𝔤₀" => SignatureRealLieAlgebra E I F K
local notation "𝔤" => ℂ ⊗[ℝ] (𝔤₀)
local notation "N" => OrthogonalCompactIndex E I F K
local notation "u" => firstAxis E I F K

/-- Reflection of the first axis of a single plane. -/
def planeFlip (p : I ⊕ K) : (𝔤) ≃ₗ⁅ℂ⁆ (𝔤) :=
  complexificationLieEquiv (flipReal E I F K ((u) p))

variable [Subsingleton E] [Subsingleton F]
  {A₀ : Type} [CommRing A₀] [HopfAlgebra ℝ A₀]
  [FiniteDimensional ℝ (SignatureRealLieAlgebra E I F K)] [IsSemisimple ℝ (SignatureRealLieAlgebra E I F K)] [IsKilling ℂ (ℂ ⊗[ℝ] (SignatureRealLieAlgebra E I F K))]
  (P : CartanPair A₀ (SignatureRealLieAlgebra E I F K)) (hθ : P.theta = signatureRealCartan E I F K)
  {B : Type} [CommRing B] [HopfAlgebra ℂ B]
  (D : CompactWeightData P) (Q : ProperThetaStableParabolic P B) (C : BottomLayerCartan D Q)
  (hD : D.h = signatureStandardCompactCartan E I F K P)

local notation "b₀" => signatureChosenCompactCartanEquiv E I F K P D hθ hD
local notation "b₁" => signatureOriginalFullCartanBasis E I F K P hθ D Q C hD
local notation "e₁" => signatureOriginalFullCartanDualBasis E I F K P hθ D Q C hD
local notation "f₁" => planeFlip E I F K

/-- A plane basis vector of the full Cartan is the imaginary multiple
of the real infinitesimal rotation, including in odd signature. -/
theorem full_plane (p : I ⊕ K) :
    ((b₁) (.inl p)).val = Complex.I ⊗ₜ[ℝ] plane E I F K p := by
  let t := (Pi.single p 1 : I ⊕ K → ℂ)
  have hi : (b₁) (.inl p) = C.includeCompact ((b₀).symm t) := by
    simp only [signatureOriginalFullCartanBasis,Basis.coe_ofEquivFun]
    change (signatureNormalizedFullCartanCoordinateEquiv E I F K P hθ D Q C hD).symm
      (LinearEquiv.sumArrowLequivProdArrow (I ⊕ K) (E × F) ℂ ℂ (Pi.single (.inl p) 1)) = _
    rw [sumArrow_single_left,LinearEquiv.symm_apply_eq]
    simp only [signatureNormalizedFullCartanCoordinateEquiv,LinearEquiv.trans_apply,
      signatureOriginalFullCartanCoordinateEquiv_include,LinearEquiv.apply_symm_apply,
      LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, map_zero]
    rfl
  rw [hi,C.include_eq]
  have ht : t = (fun q ↦ ((Pi.single p 1 : I ⊕ K → ℝ) q : ℂ)) := by
    funext q
    by_cases h : q = p <;> simp [t,Pi.single_apply,h]
  rw [ht]
  exact signature_compact_real_coordinates_ambient E I F K P hθ D hD (Pi.single p 1)

variable [IsEmpty (E × F)]

theorem planeFlip_basis (p : I ⊕ K) (j : (I ⊕ K) ⊕ (E × F)) :
    (f₁) p ((b₁) j).val = if j = .inl p then -((b₁) j).val else ((b₁) j).val := by
  rcases j with q | z
  · rw [full_plane,planeFlip,complexificationLieEquiv_tmul,flipReal_plane]
    by_cases h : q = p <;> simp [h,TensorProduct.tmul_neg]
  · exact isEmptyElim z

include C hθ hD in
theorem planeFlip_normalizes (p : I ⊕ K) :
    Q.C.h.map ((f₁) p).toLieHom = Q.C.h :=
  axis_normalizes Q.C.h (b₁) ((f₁) p) (.inl p) (planeFlip_basis E I F K P hθ D Q C hD p)

theorem planeFlip_pullback (p : I ⊕ K) (hh : Q.C.h.map ((f₁) p).toLieHom = Q.C.h)
    (x : Dual ℂ Q.C.h) (j : (I ⊕ K) ⊕ (E × F)) :
    (e₁).repr (x.comp (((f₁) p).ofSubalgebras Q.C.h Q.C.h hh).toLinearEquiv.toLinearMap) j =
      if j = .inl p then -(e₁).repr x j else (e₁).repr x j :=
  axis_pullback Q.C.h (b₁) ((f₁) p) (.inl p) (planeFlip_basis E I F K P hθ D Q C hD p) hh x j

end ClassicalFPP.OrthogonalReflection
