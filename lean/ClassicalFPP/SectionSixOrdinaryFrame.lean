import ClassicalFPP.SectionSixOrdinaryAction
import ClassicalFPP.SectionSixOrdinaryConjugation
import ClassicalFPP.SectionSixCartanForms
import ClassicalFPP.SectionSixSplitRho
import ClassicalFPP.CartanHermitianForm

/-! The fixed and moving parameters under an orthogonal change of frame. -/

noncomputable section
open Representation UniversalEnvelopingAlgebra Langlands.RealCoveringGroups
  ClassicalFPP.RationalComodule
open scoped TensorProduct Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalFPP.SectionSix

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped ComplexConjugate
open OrdinaryInduction LieAlgebra SectionFour
set_option quotPrecheck false
local notation "Ray" => Set.Ici (0 : ℝ)
local notation "o" => (⟨0, Set.mem_Ici.mpr (le_refl (0 : ℝ))⟩ : Ray)
local notation "oneRay" => (⟨1, Set.mem_Ici.mpr (zero_le_one (α := ℝ))⟩ : Ray)
variable {A B g₀ l K : Type} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g₀] [LieAlgebra ℝ g₀] [FiniteDimensional ℝ g₀] [IsSemisimple ℝ g₀]
  [IsKilling ℂ (ℂ ⊗[ℝ] g₀)] [LieRing l] [LieAlgebra ℂ l] [Group K]
  {P : CartanPair A g₀} [P.pairCoordinates.Presentation] {M : GKCoordinates B l} [M.Presentation]
  (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
  (κ : K →* WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))

local notation "𝔤" => ℂ ⊗[ℝ] g₀
local notation "p" => N.parabolicData.parabolic
local notation "θ" => complexificationLieEquiv P.theta
local notation "r₀" => N.parabolicData.compact.coordinate
local notation "proj₀" => N.parabolicData.projection
variable {a : Type} [AddCommGroup a] [Module ℂ a] (S : SplitData N a)
  (ν ξ : Module.Dual ℂ a)

/-- The parameter of normalized induction on the entire complex line.
The real ray is the subset used for deformation. -/
def splitLine (t : ℂ) : PairCharacter N.parabolicData.parabolicPair :=
  S.character (ν + t • ξ)

/-- The correction by a compact element fixes the inducing data when
it fixes the initial parameter and its direction separately. Only the
original Levi action on the inducing module occurs here. -/
inductive FrameSymmetry (N : NormalizedData P.pairCoordinates M) (Z : Representations.{0} M)
    (S : SplitData N a) (ν ξ : Module.Dual ℂ a) : Prop where
  | inner (k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ))
    (central : ∀ q, k * q = q * k)
    (implements : ∀ x, atPoint k.ofConv P.adjoint x = (θ) x)
  | reflection
    (hB : AlgebraicPointsSeparate B)
    (k : WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)) (j : N.parabolicData.parabolic ≃ₗ⁅ℂ⁆ N.parabolicData.parabolic)
    (hj : ∀ x, atPoint k.ofConv P.adjoint ((θ) x.val) = (j x).val)
    (β : (B →ₐ[ℂ] ℂ) ≃ (B →ₐ[ℂ] ℂ))
    (hβ : ∀ q, k * WithConv.toConv (q.comp N.parabolicData.compact.coordinate.toAlgHom) =
      WithConv.toConv ((β q).comp N.parabolicData.compact.coordinate.toAlgHom) * k)
    (U : Z.V ≃ₗ[ℂ] Z.V)
    (hZ : ∀ x z, U (Z.action (N.parabolicData.projection (j x)) z) = Z.action (N.parabolicData.projection x) (U z))
    (hK : ∀ q z, U (atPoint (β q) Z.coaction z) = atPoint q Z.coaction (U z))
    (hker : ∀ x, N.parabolicData.projection (j x) = 0 ↔ N.parabolicData.projection x = 0)
    (hν : ∀ x, ν (S.projection (j x)) = ν (S.projection x))
    (hξ : ∀ x, ξ (S.projection (j x)) = ξ (S.projection x))

/-- On every normalized standard module on the ray, the Cartan twist
is isomorphic to the original module. The half-density is preserved
because the correcting conjugation preserves the nilradical. -/
theorem FrameSymmetry.twist
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hf : FrameSymmetry N Z S ν ξ) (t : Ray) :
    TwistInvariant (ordinaryRay N Z (splitLine N S ν ξ) t) (θ) := by
  cases hf with
  | inner k h he => exact TwistInvariant.of_inner _ hA k h he
  | reflection hB k j hj β hβ U hZ hK hker hν hξ =>
    let χ := splitLine N S ν ξ t.val
    have hc : (χ.value : B) = 1 := S.compact_trivial _
    have hd (x : p) : χ.differential (j x) = χ.differential x := by
      simp only [χ, splitLine, S.differential, LinearMap.add_apply, LinearMap.smul_apply,
        hν, hξ]
    let σ := (θ).trans (atPointLieEquiv k.ofConv P.adjoint P.preservesBracket)
    have hs (x : p) : σ x.val = (j x).val := by
      change atPointLieEquiv k.ofConv P.adjoint P.preservesBracket ((θ) x.val) = _
      rw [atPointLieEquiv_apply]
      exact hj x
    have hr := N.halfDensity_eq_of_conjugate_kernel N σ j hs hker
    have hi : (θ).toLieHom.comp P.pairCoordinates.inclusion = P.pairCoordinates.inclusion :=
      LieHom.ext (cartan_fixes_inclusion P)
    have ha : ((θ).toLieHom.toLinearMap.rTensor (ℂ ⊗[ℝ] A)).comp P.adjoint.coact =
        P.adjoint.coact.comp (θ).toLieHom.toLinearMap :=
      colinear_of_algebraicPoints (c := P.adjoint) (d := P.adjoint) hA _
        (P.complexificationTheta_atPoint hA)
    refine induction_twist_of_conjugacy N P.preservesBracket χ Z (θ)
      (parabolic_complexTheta_involutive (P := P)) hi ha hB k j hj β hβ U ?_ ?_
    · intro x z
      let v : Z.V := z
      have h := congrArg (fun u : Z.V ↦ U u) (N.parameterFibre_action χ Z (j x) v)
      refine h.trans (Eq.trans ?_ (N.parameterFibre_action χ Z x (U v)).symm)
      rw [map_add, map_smul, hZ, hr, hd]
    · intro q z
      have h := N.parameterFibre_coaction_eq χ Z hc
      exact (congrArg (fun c ↦ U (atPoint (β q) c z)) h).trans
        ((hK q z).trans (congrArg (fun c ↦ atPoint q c (U z)) h.symm))

end ClassicalFPP.SectionSix
