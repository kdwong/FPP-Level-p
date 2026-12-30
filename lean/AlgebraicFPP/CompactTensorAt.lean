import ClassicalFPP.ZuckermanRelativeTensorProjection

/-! Application of the relative tensor comparison with two resolutions. -/
noncomputable section

open CategoryTheory ClassicalFPP.Representations ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace ClassicalFPP
namespace LieCochain

universe u

variable {A B g : Type u} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B) (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (d : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      TauCeti.Comodule.coactComponent (tangentFunctional B d) x = ⁅P.inclusion d, x⁆)
  (hQ : Function.Surjective Q.inclusion) (hred : IsLinearlyReductive.{u} B)
  {P' : GKCoordinates A g} [P'.Presentation] (r : GKCoordinates.CompactRestriction P' P)
  (hA : AlgebraicPointsSeparate A)
  (W U : Representations.{u} P') [FiniteDimensional ℂ W.V] [FiniteDimensional ℂ U.V]

local notation "W₀" => restrictCompact r W
local notation "U₀" => restrictCompact r U
local notation "WU" => tensorProduct W U hA
local notation "WU₀" => restrictCompact r (WU)
local notation "G₀" => tensorRight (finiteDualModule hB (U₀)) hB
local instance : FiniteDimensional ℂ (W₀).V :=
  inferInstanceAs (FiniteDimensional ℂ W.V)

local instance : FiniteDimensional ℂ (U₀).V :=
  inferInstanceAs (FiniteDimensional ℂ U.V)

local instance : FiniteDimensional ℂ (WU₀).V :=
  inferInstanceAs (FiniteDimensional ℂ (W.V ⊗[ℂ] U.V))

local instance : FiniteDimensional ℂ (WU).V :=
  inferInstanceAs (FiniteDimensional ℂ (W.V ⊗[ℂ] U.V))

local instance :
    FiniteDimensional ℂ ((restrictCompactFunctor r).obj (WU)).V :=
  inferInstanceAs (FiniteDimensional ℂ (W.V ⊗[ℂ] U.V))

variable (hP' : EnvelopingCoaction.PreservesBracket P'.adjoint)
  (hfull : Function.Surjective P'.inclusion) (hAred : IsLinearlyReductive.{u} A)

local notation "RΓ" => zuckermanDerived hP' hP r.coordinate.toCoalgHom.toLinearMap
local notation "F" => Functor.obj (linearCoyoneda ℂ _) (Opposite.op W)
local notation "C" => zuckermanCompactHomIsoRelativeCohomology H P Q hP hi hB hinc hder
  hQ hred r hP' hfull hAred
local notation "GW₀" => tensorRight (finiteDualModule hB (W₀)) hB
local notation "CoF" => relativePairCoefficientCochainFunctor H P Q hP hi hB hinc hder hQ
local notation "CoH" n => (CoF) ⋙
  HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) n

/-- Evaluate the tensor comparison at one morphism. The resolution
used for the tensor operation may differ from the one used for the
two cohomology identifications. -/
theorem zuckermanCompactHom_tensor_at
    (V : Representations.{u} P) (a : V ⟶ (G₀).obj V)
    (I J : CategoryTheory.InjectiveResolution V) (n : ℕ)
    (x : W ⟶ (RΓ n).obj V) (y : (WU) ⟶ (RΓ n).obj V)
    (hy : y = (tensorRightHomIso hA W U).inv.app ((RΓ n).obj V)
      (x ≫ (RΓ n).map a ≫ (zuckermanDerivedTensorDualIsoObj r hA hB U hP' hP V I n).inv)) :
    ((C) (WU) V J n).hom y =
      (CoH n).map ((GW₀).map a ≫ (restrictCompactTensorDualCompIso r hA hB W U).hom.app V)
        (((C) W V J n).hom x) := by
  have h := zuckermanCompactHomIsoRelativeCohomology_tensorCoefficient_restricted
    H P Q hP hi hB hinc hder hQ hred r hA W U hP' hfull hAred V a I n
  rw [hy,zuckermanCompactHomIsoRelativeCohomology_resolution H P Q hP hi hB hinc hder hQ hred
    r (WU) hP' hfull hAred V J I n,
    zuckermanCompactHomIsoRelativeCohomology_resolution H P Q hP hi hB hinc hder hQ hred
    r W hP' hfull hAred V J I n]
  let N := (CoH n).obj ((tensorRight (finiteDualModule hB (WU₀)) hB).obj V)
  exact congrArg (fun d : ModuleCat.of ℂ (W ⟶ (RΓ n).obj V) ⟶ N ↦ d x) h

end LieCochain

end ClassicalFPP
