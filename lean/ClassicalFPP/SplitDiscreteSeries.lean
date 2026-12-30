import AlgebraicFPP.Symplectic.SignPresentation
import AlgebraicFPP.Symplectic.SplitPair
import AlgebraicFPP.HCForms
import ClassicalFPP.OrdinaryLinearLeviCoordinates
import ClassicalFPP.SectionFourLemma47StandardModule
import ClassicalFPP.SectionFourOriginalCompactTypes
import ClassicalFPP.SectionFourOriginalPhaseCoordinates
import ClassicalFPP.SectionFourPairCoordinateTransport
import ClassicalFPP.SectionFourZeroFineOccurrence
import ClassicalFPP.SectionFourZeroSplitParabolic
import ClassicalFPP.SectionFourLemma47AssociatedParabolics

/-! Cuspidal inducing coefficients for real split symplectic flags.
All representations retain the full compact group of the Levi. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct ComplexConjugate

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 400000
set_option maxRecDepth 3000

namespace ClassicalFPP.SectionFour
open OrdinaryInduction
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance (n : ℕ) : IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_sp
private local instance (n : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin n) ℝ) := isKilling_complexification

variable {n : ℕ}
local notation "Ax" => Fin n ⊕ Fin n
local notation "w" => splitDiagonalWeights (R := ℝ) («I» := Fin n)
local notation:max "B" a:arg => (ℂ ⊗[ℝ] lemma47SplitCompactCoordinate a)
local notation:max "r" a:arg => lemma47SplitCompactComplexRestriction a
local notation:max "l" a:arg => lemma47OriginalSplitLeviLie n a
local notation:max "p" a:arg => lemma47OriginalSplitParabolicLie n a
local notation:max "L" a:arg => lemma47SplitLeviPair a
local notation "P₀" => originalSymplecticCartanPair n

/-- The discrete series of a product of real linear factors of orders
one and two, trivial on the connected split centre.  The integer on
each plane is the least absolute circle weight. The coordinate and
Lie algebra isomorphisms specify the entire identification with the
split Levi. The differential must carry real vectors to real plane
matrices modulo the scalar part. Associated flags may be used to
realize the same module. -/
inductive LinearDiscreteSeriesPresentation (d : Fin n → ℝ)
    (Z : Representations.{0} (lemma47SplitLeviPair d)) : Prop where
  | ofTensor
      (O : Type)
      [ring : CommRing O]
      [hopf : HopfAlgebra ℝ O]
      (g : Type)
      [lie : LieRing g]
      [algebra : LieAlgebra ℂ g]
      (M : GKCoordinates (ℂ ⊗[ℝ] O) g) [M.Presentation]
      (J : Type)
      [finite : Fintype J]
      [dec : DecidableEq J]
      (F : J → Type)
      [size : ∀ i, Fintype (F i)]
      [eq : ∀ i, DecidableEq (F i)]
      (coordinates : LinearLeviCoordinates F M)
      (weight : LinearLeviPlaneIndices F → ℕ)
      (discrete : ∀ i, 2 ≤ weight i)
      (character : GroupLike ℂ (ℂ ⊗[ℝ] O))
      (parity : (character : ℂ ⊗[ℝ] O) ^ 2 = 1)
      (source : Representations.{0} M)
      (series : DiscretePlaneTensorRealization source weight
        (LinearLeviCoordinates.plane F M coordinates) coordinates.compact character)
      (x : Fin n → ℝ)
      (same : ∀ i j, w x i = w x j ↔ w d i = w d j)
      (frame : (ℂ ⊗[ℝ] O) ≃ₐc[ℂ] B x)
      (differential : l x →ₗ⁅ℂ⁆ g)
      (bijective : Function.Bijective differential)
      (realPlane : ∀ (X : l x) (Y : LieAlgebra.Symplectic.sp (Fin n) ℝ),
        X.val = (1 : ℂ) ⊗ₜ[ℝ] Y → ∀ i : LinearLeviPlaneIndices F,
        ∃ T : Matrix (Fin 2) (Fin 2) ℝ,
          LinearLeviCoordinates.plane F M coordinates i (differential X) =
            RealPlane.planeTracelessProjection (T.map (algebraMap ℝ ℂ)))
      (tangent : ∀ D, differential ((L x).inclusion D) =
        M.inclusion (coordinateTangentMap frame.toBialgHom D))
      (adjoint : ∀ q Y, differential (atPoint q (L x).adjoint Y) =
        atPoint (q.comp frame.toBialgHom.toAlgHom) M.adjoint (differential Y))
      (points : AlgebraicPointsSeparate (B x))
      (restriction : B x →ₐc[ℂ] B d)
      (compatible : restriction.comp (r x) = r d)
      (identification : Z ≅ (lemma47AssociatedLeviTransport x d same restriction compatible).obj
        (pairCoordinateTransport M (L x) frame.toBialgHom differential tangent adjoint points source)) :
      LinearDiscreteSeriesPresentation d Z

/-- A discrete inducing coefficient in the two conventions for the
Langlands decomposition. With the finite sign group the Lie projection
omits the split torus. With the full Levi it is the identity. -/
inductive DiscreteSplitFibre :
    ∀ (d : Fin n → ℝ) {C h : Type} [CommRing C] [HopfAlgebra ℂ C] [LieRing h] [LieAlgebra ℂ h]
      (Q : GKCoordinates C h) [Q.Presentation], ((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐc[ℂ] C) →
      (l d →ₗ⁅ℂ⁆ h) → Representations.{0} Q → Prop
  | minimal {d : Fin n → ℝ} (hd : Function.Injective (w d)) (χ : ZeroSignCharacters n) :
      DiscreteSplitFibre d (zeroSignCartanPair n) (zeroSignRestriction n) 0
        (zeroFineSignModule (zeroSignCartanPair n) χ)
  | linear {d : Fin n → ℝ} (Z : Representations.{0} (L d)) (h : LinearDiscreteSeriesPresentation d Z) :
      DiscreteSplitFibre d (L d) (r d) (LieHom.id : l d →ₗ⁅ℂ⁆ l d) Z
  /-- Products with scalar holomorphic discrete series in the residual
  symplectic group. The scalar is strictly greater than its rank.
  The displayed primitive vector specifies which discrete series occurs. -/
  | symplectic {m R j b : ℕ}
      (e : Fin m ⊕ Sigma (@lemma47SplitBlockAxes R j b) ≃ Fin n)
      (g : Lemma47SplitBlock R j b → ℝ) (hg : ∀ i, 0 < g i) (hi : Function.Injective g)
      (A : ℕ) (hA : m < A) (a : ℕ)
      (k : Fin R → ℕ) (hk : ∀ i, 0 < k i) (hk₂ : ∀ i, 2 ≤ k i)
      (H : Langlands.HarishChandra.HC.{0} (splitSymplecticPresentation m).pair)
      (irreducible : (ABPTV.inCoordinates (splitSymplecticPresentation m) H).IsIrreducible) (unitary : ABPTV.IsUnitarizable (splitSymplecticPresentation m) H)
      (z : H.obj.V) (hz : z ≠ 0)
      (scalar : ∀ X : Matrix (Fin m) (Fin m) ℂ,
        originalCompactMatrixAction m (ABPTV.inCoordinates (splitSymplecticPresentation m) H).coaction X z = ((A : ℂ) * X.trace) • z)
      (lower : ∀ X : symmetricMatrices (Fin m), H.obj.lieAction
        ((originalNativeSymplecticMatrixCoordinates m).lie.symm (symplecticLower X)) z = 0) :
      DiscreteSplitFibre (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g)
        (lemma47SplitLeviPair (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g))
        (lemma47SplitCompactComplexRestriction (lemma47SplitAxis (@lemma47SplitBlockAxes R j b) e g))
        LieHom.id (lemma47SplitInducingCoefficient e g hg hi a k hk (ABPTV.inCoordinates (splitSymplecticPresentation m) H))
  /-- Changing the associated flag transports the entire coefficient. -/
  | associated {x d : Fin n → ℝ}
      (same : ∀ i j, w x i = w x j ↔ w d i = w d j)
      (f : B x →ₐc[ℂ] B d) (hf : f.comp (r x) = r d)
      {Z : Representations.{0} (L x)}
      (h : DiscreteSplitFibre x (L x) (r x) LieHom.id Z) :
      DiscreteSplitFibre d (L d) (r d) LieHom.id
        ((lemma47AssociatedLeviTransport x d same f hf).obj Z)

end ClassicalFPP.SectionFour
