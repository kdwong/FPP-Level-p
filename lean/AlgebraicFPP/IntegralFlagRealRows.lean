import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralFlagPlaneOrder
import ClassicalFPP.SectionSixRotationCoordinates

/-! Recovering the two rows of §6 from a real basis and the action of the compact Cartan. -/
set_option Elab.async false


noncomputable section
open Module LieAlgebra Langlands.RealCoveringGroups Representation ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K A g V : Type} [Group K] [CommRing A] [HopfAlgebra ℝ A]
  [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsSemisimple ℝ g]
  [AddCommGroup V] [Module ℂ V] {P : CartanPair A g}
  {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}


open VectorIndex

variable {D : CompactWeightData P} {s δ : ℕ} {e : Fin s → Dual ℂ D.h}
  {ρ : Representation ℂ K V}

def RealRow (P : CartanPair A g) {D : CompactWeightData P} (e : Fin s → Dual ℂ D.h)
    {κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)}
    {ρ : Representation ℂ K V} (X : RationalAction κ ρ)
    (b : Basis (VectorIndex s δ) ℂ V) : Prop :=
  ∀ (T : D.h) j, compactRationalLieAction P X.action T.val (eigenBasis b j) =
    orientedValue (fun i ↦ e i T) δ false j • eigenBasis b j

namespace IntegralDatum
variable {u ε : ℕ} {R : IntegralDatum}
  {t : Basis (Fin u ⊕ Fin s) ℂ (Dual ℂ D.h)}
  {α : Representation ℂ K R.LargeSpace} {β : Representation ℂ K R.SmallSpace}
  {X : RationalAction κ α} {Z : RationalAction κ β}

def largeOfReal {b : Basis (VectorIndex u ε) ℂ R.LargeSpace}
    (h : RealRow P (D := D) (fun i ↦ t (.inl i)) X b)
    (hr : HasRotations α b (fun k ↦ β k = 1)) (ho : OrthogonalForm α) :
    LargeRowAxes t X β ε where
  B := ⟨_,h⟩
  b := b
  rotations := hr
  form := ho
  real := by
    refine ⟨Nat.zero_add _,?_,?_,?_⟩
    · intro i j he
      have hij : j = i := Fin.ext (he.trans (Nat.zero_add _))
      subst j
      exact eigenBasis_apply _ _
    · intro i j he
      have hij : j = i := Fin.ext (he.trans (Nat.zero_add _))
      subst j
      exact eigenBasis_apply _ _
    exact fun z ↦ eigenBasis_apply _ _

def smallOfReal (T : PlaneOrder R s δ)
    (h : RealRow P (D := D) (fun i ↦ t (.inr i)) Z T.row)
    (hr : HasRotations β R.realVector
      (fun k ↦ α k = 1 ∧ ∀ i, β k (R.isotropicBasis i) = R.isotropicBasis i)) :
    SmallRowAxes t α Z δ where
  B := ⟨_,h⟩
  planes i j h := by
    change eigenBasis T.row (.inl j) = _
    rw [eigenBasis_apply,eigenvectors,polar,(T.head i j h).1,(T.head i j h).2]
    exact R.euclidean_pos _
  l := T.l
  a := T.a
  rotations := hr
  real := by
    refine ⟨T.size,?_,?_,?_⟩
    · intro i j he
      change eigenBasis T.row (.inl j) = _
      rw [eigenBasis_apply,eigenvectors,polar,(T.tail i j he).1,(T.tail i j he).2]
      rfl
    · intro i j he
      change eigenBasis T.row (.inr (.inl j)) = _
      rw [eigenBasis_apply,eigenvectors,polar,(T.tail i j he).1,(T.tail i j he).2]
      rfl
    intro z
    exact (eigenBasis_apply _ (.inr (.inr z))).trans (T.unpaired z)

#print axioms smallOfReal
end IntegralDatum
end ClassicalFPP.SectionSix
