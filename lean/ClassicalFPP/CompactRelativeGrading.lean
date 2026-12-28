import ClassicalFPP.CompactPairExteriorNaturality
import ClassicalFPP.GradedTripleTensorCoinvariants
import ClassicalFPP.GradedKernelCoinvariants
import ClassicalFPP.PairTensor
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

noncomputable section

open CategoryTheory TauCeti.Comodule WithConv ClassicalFPP.RationalComodule Langlands.RealCoveringGroups
open ClassicalFPP.CompactHecke
open scoped TensorProduct

set_option quotPrecheck false

namespace ClassicalFPP.LieCochain

universe u

variable {B g ι : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g] [DecidableEq ι]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact =
    P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : letI := P.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ B) (x : g),
      coactComponent (tangentFunctional B D) x = ⁅P.inclusion D, x⁆)
  (hQ : Function.Surjective Q.inclusion)
  (D : ι → TauCeti.Subcoalgebra ℂ B)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (i₀ : ι) (h₀ : (D i₀).toSubmodule = ℂ ∙ (1 : B))
  (t : AlgebraicGroupLieAlgebra ℂ B)

variable {Y Y' : Representations.{u} P} (f : Y ⟶ Y') (U : Representations.{u} P)

local instance gradedRelativeChainsAddGroup {L V : Type*} [AddCommGroup L] [Module ℂ L]
    [AddCommGroup V] [Module ℂ V] (n : ℕ) : AddCommGroup (Chains L V n) :=
  TensorProduct.addCommGroup

local notation "W" => g ⧸ H.toSubmodule
local notation "c" => quotientAdjointComodule H P Q hi hB
local notation "T" => Representations.tensorRight U hB
local notation "F" => compactPairRelativeCoefficientChainMap H P Q hP hi hB ((T).map f)
local notation "E" => fun V ↦ compactPairExteriorEquiv H P Q hP hi hB hinc hder V hQ

local notation "A[" V "]" => comoduleAction V (toConv (tangentFunctional B t))

private abbrev exteriorTensorCoaction (n : ℕ) :
    TauCeti.Comodule ℂ B ((⋀[ℂ]^n W) ⊗[ℂ] U.V) :=
  letI := exteriorPowerComodule c n
  letI := U.coaction
  tensor ℂ B (⋀[ℂ]^n W) U.V

include hinc hder hQ in
set_option maxHeartbeats 1300000 in
/-- A degreewise isomorphism on exterior tensor coinvariants gives an
isomorphism of relative compact chain complexes. -/
theorem compactPairRelativeTensorChainMap_isIso_of_tensorCoinvariants
    (hbij : ∀ n : ℕ,
      letI := Y.coaction
      letI := Y'.coaction
      letI := exteriorTensorCoaction H P Q hi hB U n
      letI := tensor ℂ B Y.V ((⋀[ℂ]^n W) ⊗[ℂ] U.V)
      letI := tensor ℂ B Y'.V ((⋀[ℂ]^n W) ⊗[ℂ] U.V)
      let f₀ := Representations.toComoduleHom (Representations.morphism_intertwines f)
      Function.Bijective (CompactHecke.coinvariantMap
        (Hom.tensorMap f₀ (Hom.id ℂ B ((⋀[ℂ]^n W) ⊗[ℂ] U.V))))) :
    IsIso F := by
  have hcomp (n : ℕ) : IsIso ((F).f n) := by
    let _ := Y.coaction
    let _ := Y'.coaction
    let _ := U.coaction
    let _ := exteriorPowerComodule c n
    let _ := ((T).obj Y).coaction
    let _ := ((T).obj Y').coaction
    let _ := rationalChainComodule c ((T).obj Y).coaction n
    let _ := rationalChainComodule c ((T).obj Y').coaction n
    let f₀ := Representations.toComoduleHom (Representations.morphism_intertwines f)
    let f₁ := Representations.toComoduleHom (Representations.morphism_intertwines ((T).map f))
    let j := exteriorCoefficientHom c ((T).obj Y).coaction ((T).obj Y').coaction f₁ n
    let _ := tensor ℂ B Y.V U.V
    let _ := tensor ℂ B Y'.V U.V
    have transfer (d : TauCeti.Comodule ℂ B (Y.V ⊗[ℂ] U.V))
        (d' : TauCeti.Comodule ℂ B (Y'.V ⊗[ℂ] U.V))
        (hd : d = tensor ℂ B Y.V U.V) (hd' : d' = tensor ℂ B Y'.V U.V)
        (l : letI := d; letI := d'; Hom ℂ B (Y.V ⊗[ℂ] U.V) (Y'.V ⊗[ℂ] U.V))
        (hl : l.toLinearMap = TensorProduct.map f₀.toLinearMap (LinearMap.id : Module.End ℂ U.V)) :
        letI := rationalChainComodule c d n
        letI := rationalChainComodule c d' n
        Function.Bijective (CompactHecke.coinvariantMap (exteriorCoefficientHom c d d' l n)) := by
      subst d d'
      have e : l = Hom.tensorMap f₀ (Hom.id ℂ B U.V) :=
        Hom.ext fun x ↦ LinearMap.congr_fun hl x
      rw [e]
      exact CompactHecke.coinvariantMap_tensorMiddle_bijective_of_tensorMap hB f₀ (hbij n)
    have hb : Function.Bijective (CompactHecke.coinvariantMap j) :=
      transfer ((T).obj Y).coaction ((T).obj Y').coaction
        (Representations.tensorProduct_coaction Y U hB)
        (Representations.tensorProduct_coaction Y' U hB) f₁ rfl
    let e := E ((T).obj Y) n
    let e' := E ((T).obj Y') n
    have hs (x : (compactPairRelativeChainComplex H P Q hP hi hB ((T).obj Y)).X n) :
        e' (((F).f n).hom x) = CompactHecke.coinvariantMap j (e x) :=
      compactPairExteriorEquiv_naturality H P Q hP hi hB hinc hder hQ ((T).map f) n x
    apply (ConcreteCategory.isIso_iff_bijective _).2
    change Function.Bijective ((F).f n).hom
    constructor
    · intro x y hh
      apply e.injective
      apply hb.1
      rw [← hs x, ← hs y, hh]
    · intro y
      obtain ⟨z, hz⟩ := hb.2 (e' y)
      obtain ⟨x, hx⟩ := e.surjective z
      exact ⟨x, e'.injective ((hs x).trans ((congrArg (CompactHecke.coinvariantMap j) hx).trans hz))⟩
  letI : ∀ n, IsIso ((F).f n) := hcomp
  exact HomologicalComplex.Hom.isIso_of_components F

include hinc hder hQ hD h₀ in
set_option maxHeartbeats 1300000 in
/-- A coefficient inclusion that contains the contributing grades induces an
isomorphism of relative compact chain complexes after tensoring with the
fixed coefficient. -/
theorem compactPairRelativeTensorChainMap_isIso_of_weight_bound
    (hf : Function.Injective (Representations.linearMap f)) (a : ℝ)
    (hY : letI := Y'.coaction; (⨆ z : ℂ, (A[Y'.V]).eigenspace z) = ⊤)
    (hF : letI := Y'.coaction; ∀ z : ℂ, z.re ≤ a →
      (A[Y'.V]).eigenspace z ≤ LinearMap.range (Representations.linearMap f))
    (hU : ∀ n, letI := exteriorTensorCoaction H P Q hi hB U n;
      (⨆ z : ℂ, (A[(⋀[ℂ]^n W) ⊗[ℂ] U.V]).eigenspace z) = ⊤)
    (hbound : ∀ n, letI := exteriorTensorCoaction H P Q hi hB U n;
      ∀ z : ℂ, z.re < -a → (A[(⋀[ℂ]^n W) ⊗[ℂ] U.V]).eigenspace z = ⊥) :
    IsIso F := by
  apply compactPairRelativeTensorChainMap_isIso_of_tensorCoinvariants H P Q hP hi hB hinc hder hQ f U
  intro n
  let _ := Y.coaction
  let _ := Y'.coaction
  let _ := exteriorTensorCoaction H P Q hi hB U n
  exact CompactHecke.coinvariantMap_tensorMap_bijective_of_weight_bound t D hD i₀ h₀
    (Representations.toComoduleHom (Representations.morphism_intertwines f)) hf a hY (hU n) (hbound n) hF

include hinc hder hQ hD h₀ in
set_option maxHeartbeats 1000000 in
/-- A coefficient map induces an isomorphism of compact relative chains if
its image contains the contributing grades and its kernel has strictly
larger grading. -/
theorem compactPairRelativeTensorChainMap_isIso_of_kernel_weight_bound
    (a : ℝ)
    (hY : letI := Y'.coaction; (⨆ z : ℂ, (A[Y'.V]).eigenspace z) = ⊤)
    (hF : letI := Y'.coaction; ∀ z : ℂ, z.re ≤ a →
      (A[Y'.V]).eigenspace z ≤ LinearMap.range (Representations.linearMap f))
    (hK : letI := Y.coaction; letI := Y'.coaction
      let f₀ := Representations.toComoduleHom (Representations.morphism_intertwines f)
      let K := LinearMap.ker f₀.toLinearMap
      letI : TauCeti.Comodule ℂ B K := (RationalComodule.kernel f₀).instComodule
      (⨆ z : ℂ, (A[K]).eigenspace z) = ⊤ ∧
        ∀ z : ℂ, z.re ≤ a → (A[K]).eigenspace z = ⊥)
    (hU : ∀ n, letI := exteriorTensorCoaction H P Q hi hB U n;
      (⨆ z : ℂ, (A[(⋀[ℂ]^n W) ⊗[ℂ] U.V]).eigenspace z) = ⊤)
    (hbound : ∀ n, letI := exteriorTensorCoaction H P Q hi hB U n;
      ∀ z : ℂ, z.re < -a → (A[(⋀[ℂ]^n W) ⊗[ℂ] U.V]).eigenspace z = ⊥) :
    IsIso F := by
  apply compactPairRelativeTensorChainMap_isIso_of_tensorCoinvariants H P Q hP hi hB hinc hder hQ f U
  intro n
  let _ := Y.coaction
  let _ := Y'.coaction
  let _ := exteriorTensorCoaction H P Q hi hB U n
  let f₀ := Representations.toComoduleHom (Representations.morphism_intertwines f)
  exact ⟨coinvariantMap_tensorMap_injective_of_kernel_weight_bound t D hD i₀ h₀ f₀
    a hK.1 hK.2 (hU n) (hbound n),
    coinvariantMap_tensorMap_surjective_of_weight_bound t f₀ a hY (hU n) (hbound n) hF⟩

end ClassicalFPP.LieCochain
