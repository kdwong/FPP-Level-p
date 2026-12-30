import SharedGK.CharacterTwists.CharacterRestriction
import ClassicalFPP.SectionFourCentralDualPair
import ClassicalFPP.OrdinaryOppositeTransport
import ClassicalFPP.SectionFourZeroPrincipalData
import ClassicalFPP.SectionFourCentralSplitSpace
import ClassicalFPP.SectionFourOrdinaryOppositeTransport

/-! Identity evaluation under conjugation of an algebraic ordinary
induction by the real sign automorphism. -/

noncomputable section

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Matrix LieAlgebra Langlands.RealCoveringGroups
open ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

attribute [local instance] LieRing.ofAssociativeRing

/-- An involution of an algebraic pair moves from the target to the source
of an intertwiner. Both identities follow by applying the corresponding
involution twice. -/
private theorem dualTransportIntertwines_iff
    {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    (P : GKCoordinates A g) [P.Presentation] (φ : A →ₐc[ℂ] A) (θ : g →ₗ⁅ℂ⁆ g)
    (hi : ∀ z, θ (P.inclusion z) = P.inclusion (coordinateTangentMap φ z))
    (ha : ∀ (p : A →ₐ[ℂ] ℂ) (x : g),
      θ (atPoint p P.adjoint x) = atPoint (p.comp φ.toAlgHom) P.adjoint (θ x))
    (hA : AlgebraicPointsSeparate A) (hφ : Function.Involutive φ) (hθ : Function.Involutive θ)
    (X Y : Representations.{0} P) (f : X.V →ₗ[ℂ] Y.V) :
    X.Intertwines ((pairCoordinateTransportFunctor P P φ θ hi ha hA).obj Y) f ↔
      ((pairCoordinateTransportFunctor P P φ θ hi ha hA).obj X).Intertwines Y f := by
  let T := pairCoordinateTransportFunctor P P φ θ hi ha hA
  have hp (Z : Representations.{0} P) (k : A →ₐ[ℂ] ℂ) (v : Z.V) :
      atPoint k (T.obj Z).coaction v = atPoint (k.comp φ.toAlgHom) Z.coaction v := by
    change atPoint k (pairCoordinateTransport P P φ θ hi ha hA Z).coaction v = _
    rw [pairCoordinateTransport_coaction]
    exact pairCoordinate_corestrict_atPoint φ Z.coaction k v
  have hs (k : A →ₐ[ℂ] ℂ) : (k.comp φ.toAlgHom).comp φ.toAlgHom = k :=
    AlgHom.ext fun x ↦ congrArg k (hφ x)
  constructor
  · intro h
    refine ⟨fun z v ↦ ?_,?_⟩
    · have hz := h.1 (θ z) v
      change f (X.action (θ z) v) = Y.action (θ (θ z)) (f v) at hz
      rw [hθ z] at hz
      exact hz
    apply Eq.symm
    apply colinear_of_algebraicPoints hA (c := (T.obj X).coaction) (d := Y.coaction) f
    intro k v
    have he := atPoint_natural (k.comp φ.toAlgHom)
      (c := X.coaction) (d := (T.obj Y).coaction) f h.2.symm v
    rw [hp,hs] at he
    rw [hp]
    exact he.symm
  · intro h
    refine ⟨fun z v ↦ ?_,?_⟩
    · have hz := h.1 (θ z) v
      change f (X.action (θ (θ z)) v) = Y.action (θ z) (f v) at hz
      rw [hθ z] at hz
      exact hz
    apply Eq.symm
    apply colinear_of_algebraicPoints hA (c := X.coaction) (d := (T.obj Y).coaction) f
    intro k v
    have he := atPoint_natural (k.comp φ.toAlgHom)
      (c := (T.obj X).coaction) (d := Y.coaction) f h.2.symm v
    rw [hp,hs] at he
    rw [hp]
    exact he.symm

/-- The two restricted Lie actions give the same equation after a
surjective change of the variable in the parabolic Lie algebra. -/
private theorem dualRestrictionAction_iff
    {g d d' V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    (θ : g → g) (i : d → g) (i' : d' → g) (j : d' → d)
    (hs : Function.Surjective j) (hj : ∀ x, θ (i' x) = i (j x))
    (a : g → Module.End ℂ V) (b : d → Module.End ℂ U) (b' : d' → Module.End ℂ U)
    (hb : ∀ x, b' x = b (j x)) (f : V →ₗ[ℂ] U) :
    (∀ x v, f (a (θ (i' x)) v) = b' x (f v)) ↔
      (∀ y v, f (a (i y) v) = b y (f v)) := by
  constructor
  · intro h y v
    obtain ⟨x, rfl⟩ := hs y
    rw [← hj x, ← hb x]
    exact h x v
  · intro h x v
    rw [hj x, hb x]
    exact h (j x) v

/-- In a commuting square of coordinate maps, the new colinearity equation
is the old equation composed with the injective map $1\otimes\psi$. -/
private theorem dualRestrictionCompact_iff
    {A B V U : Type} [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    (φ : A →ₐc[ℂ] A) (ψ : B ≃ₐc[ℂ] B) (r r' : A →ₐc[ℂ] B)
    (hr : r'.comp φ = ψ.toBialgHom.comp r)
    (c : TauCeti.Comodule ℂ A V) (d d' : TauCeti.Comodule ℂ B U)
    (hd : d' = corestrictRationalComodule ψ.toBialgHom.toCoalgHom d) (f : V →ₗ[ℂ] U) :
    d'.coact.comp f = (TensorProduct.map f r'.toCoalgHom.toLinearMap).comp
      (corestrictRationalComodule φ.toCoalgHom c).coact ↔
    d.coact.comp f = (TensorProduct.map f r.toCoalgHom.toLinearMap).comp c.coact := by
  let u := ψ.toBialgHom.toCoalgHom.toLinearMap
  let T := u.lTensor U
  have hinj : Function.Injective T :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := U) u ψ.injective
  have he : r'.toCoalgHom.toLinearMap.comp φ.toCoalgHom.toLinearMap =
      u.comp r.toCoalgHom.toLinearMap := LinearMap.ext fun z ↦ DFunLike.congr_fun hr z
  have hs (z : V ⊗[ℂ] A) :
      TensorProduct.map f r'.toCoalgHom.toLinearMap
        (TensorProduct.map LinearMap.id φ.toCoalgHom.toLinearMap z) =
      TensorProduct.map LinearMap.id u (TensorProduct.map f r.toCoalgHom.toLinearMap z) := by
    rw [TensorProduct.map_map, TensorProduct.map_map, LinearMap.comp_id, LinearMap.id_comp, he]
  rw [hd]
  constructor
  · intro h
    exact LinearMap.ext fun v ↦ hinj ((LinearMap.congr_fun h v).trans (hs (c.coact v)))
  · intro h
    exact LinearMap.ext fun v ↦ (congrArg T (LinearMap.congr_fun h v)).trans (hs (c.coact v)).symm

section InvolutiveTransport

variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    (P : GKCoordinates A g) [P.Presentation] (φ : A →ₐc[ℂ] A) (θ : g →ₗ⁅ℂ⁆ g)
    (hi : ∀ z, θ (P.inclusion z) = P.inclusion (coordinateTangentMap φ z))
    (ha : ∀ (p : A →ₐ[ℂ] ℂ) (x : g),
      θ (atPoint p P.adjoint x) = atPoint (p.comp φ.toAlgHom) P.adjoint (θ x))
    (hA : AlgebraicPointsSeparate A) (hφ : Function.Involutive φ) (hθ : Function.Involutive θ)

local notation "F" => pairCoordinateTransportFunctor P P φ θ hi ha hA

include hφ hθ in
/-- Two lifts through the inducing evaluations are inverse as soon as
each evaluation has a unique endomorphism over itself. -/
private theorem centralDualEvaluation_iso {V : Type} [AddCommGroup V] [Module ℂ V]
    (X Y : Representations.{0} P) (a : X.V →ₗ[ℂ] V) (b : Y.V →ₗ[ℂ] V)
    (hf : ∃! f : X.V →ₗ[ℂ] Y.V, ((F).obj X).Intertwines Y f ∧ b.comp f = a)
    (hg : ∃! g : Y.V →ₗ[ℂ] X.V, ((F).obj Y).Intertwines X g ∧ a.comp g = b)
    (hx : ∃! f : X.V →ₗ[ℂ] X.V, X.Intertwines X f ∧ a.comp f = a)
    (hy : ∃! g : Y.V →ₗ[ℂ] Y.V, Y.Intertwines Y g ∧ b.comp g = b) :
    ∃ I : (F).obj X ≅ Y, b.comp (Representations.linearMap I.hom) = a := by
  obtain ⟨f, hfx, hfa⟩ := hf.exists
  obtain ⟨g, hgy, hgb⟩ := hg.exists
  have hgf : g.comp f = LinearMap.id := by
    apply hx.unique
    · exact ⟨Representations.intertwines_comp (Y := (F).obj Y) (f := f) (k := g) hgy ((dualTransportIntertwines_iff P φ θ hi ha hA hφ hθ X Y f).mpr hfx),
        (congrArg (fun k : Y.V →ₗ[ℂ] V ↦ k.comp f) hgb).trans hfa⟩
    · exact ⟨Representations.intertwines_id X, LinearMap.comp_id _⟩
  have hfg : f.comp g = LinearMap.id := by
    apply hy.unique
    · exact ⟨Representations.intertwines_comp (Y := (F).obj X) (f := g) (k := f) hfx ((dualTransportIntertwines_iff P φ θ hi ha hA hφ hθ Y X g).mpr hgy),
        (congrArg (fun k : X.V →ₗ[ℂ] V ↦ k.comp g) hfa).trans hgb⟩
    · exact ⟨Representations.intertwines_id Y, LinearMap.comp_id _⟩
  exact ⟨Representations.isoOfLinearEquiv (X := (F).obj X) (Y := Y) (LinearEquiv.ofLinearMap f g hfg hgf) hfx, hfa⟩

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B l} [L.Presentation]
    (N N' : OrdinaryInduction.NormalizedData P L)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (χ' : PairCharacter N'.parabolicData.parabolicPair) (Z : Representations.{0} L)

local notation "D" => N.parabolicData.parabolic
local notation "D'" => N'.parabolicData.parabolic
local notation "R" => N.parabolicData.compact.coordinate
local notation "R'" => N'.parabolicData.compact.coordinate
local notation "W" => pairCharacterTwist χ (N.inflationFunctor.obj Z)
local notation "W'" => pairCharacterTwist χ' (N'.inflationFunctor.obj Z)
local notation "S" => (N.parameterFunctor χ hP).obj Z
local notation "S'" => (N'.parameterFunctor χ' hP).obj Z
local notation "e" => N.parameterEvaluation hP χ Z
local notation "e'" => N'.parameterEvaluation hP χ' Z

section Evaluation
variable {V : Type} [AddCommGroup V] [Module ℂ V]
    (X X' : Representations.{0} P) (a : X.V →ₗ[ℂ] V) (b : X'.V →ₗ[ℂ] V)

abbrev TransportedOrdinaryEvaluation : Prop :=
  ∃ I : (F).obj X ≅ X', b.comp (Representations.linearMap I.hom) = a

abbrev TransportedOrdinaryQuotient : Prop :=
  ∀ {Y : Representations.{0} P} (q : X ⟶ Y), Function.Surjective (Representations.linearMap q) →
    ∃ (I : (F).obj X ≅ X') (q' : X' ⟶ (F).obj Y),
      b.comp (Representations.linearMap I.hom) = a ∧
      Function.Surjective (Representations.linearMap q') ∧ I.hom ≫ q' = (F).map q

private theorem quotient_of_transportedEvaluation
    (h : TransportedOrdinaryEvaluation P φ θ hi ha hA X X' a b) :
    TransportedOrdinaryQuotient P φ θ hi ha hA X X' a b := by
  intro Y q hq
  obtain ⟨I,hI⟩ := h
  refine ⟨I,I.inv ≫ (F).map q,hI,?_,I.hom_inv_id_assoc _⟩
  rw [Representations.linearMap_comp]
  exact hq.comp (Representations.forgetLinear.mapIso I.symm).toLinearEquiv.surjective

end Evaluation

/-- Transport preserves the identity evaluation on each induced module. -/
abbrev OrdinaryTransportEvaluation : Prop :=
  TransportedOrdinaryEvaluation P φ θ hi ha hA (V := Z.V) (S) (S') (e) (e')

/-- The isomorphism of induced modules also transports the chosen quotient. -/
abbrev OrdinaryTransportQuotient : Prop :=
  TransportedOrdinaryQuotient P φ θ hi ha hA (V := Z.V) (S) (S') (e) (e')

variable (ψ : B ≃ₐc[ℂ] B)
    (j : N'.parabolicData.parabolic ≃ₗ⁅ℂ⁆ N.parabolicData.parabolic)
    (hj : ∀ x : N'.parabolicData.parabolic, θ x.val = (j x).val)
    (hR : N'.parabolicData.compact.coordinate.comp φ =
      ψ.toBialgHom.comp N.parabolicData.compact.coordinate)
    (hL : ∀ x : N'.parabolicData.parabolic,
      (pairCharacterTwist χ' (N'.inflationFunctor.obj Z)).action x =
      (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action (j x))
    (hK : (pairCharacterTwist χ' (N'.inflationFunctor.obj Z)).coaction =
      corestrictRationalComodule ψ.toBialgHom.toCoalgHom
        (pairCharacterTwist χ (N.inflationFunctor.obj Z)).coaction)

include ψ j hj hR hL hK

private theorem centralDualOrdinaryRestriction_iff
    (X : Representations.{0} P) (f : X.V →ₗ[ℂ] Z.V) :
    Representations.IntertwinesRestriction (D').incl (R').toCoalgHom.toLinearMap ((F).obj X) (W') f ↔
      Representations.IntertwinesRestriction (D).incl (R).toCoalgHom.toLinearMap X (W) f :=
  and_congr
    (dualRestrictionAction_iff (V := X.V) (U := Z.V) θ (D).incl (D').incl j j.surjective hj
      X.action (W).action (W').action hL f)
    (by
      have ht : ((F).obj X).coact = (corestrictRationalComodule φ.toCoalgHom X.coaction).coact :=
        congrArg (fun c : TauCeti.Comodule ℂ A X.V ↦ c.coact)
          (pairCoordinateTransport_coaction P P φ θ hi ha hA X)
      rw [ht]
      exact dualRestrictionCompact_iff (V := X.V) (U := Z.V) φ ψ R R' hR
        X.coaction (W).coaction (W').coaction hK f)

include hφ hθ in
/-- The two universal evaluation properties suffice for transport. -/
private theorem dualOrdinaryReciprocity_iso (X Y : Representations.{0} P)
    (a : X.V →ₗ[ℂ] Z.V) (b : Y.V →ₗ[ℂ] Z.V)
    (ha₀ : Representations.IntertwinesRestriction (D).incl (R).toCoalgHom.toLinearMap X (W) a)
    (hb₀ : Representations.IntertwinesRestriction (D').incl (R').toCoalgHom.toLinearMap Y (W') b)
    (ha₁ : ∀ (U : Representations.{0} P) (f : U.V →ₗ[ℂ] Z.V),
      Representations.IntertwinesRestriction (D).incl (R).toCoalgHom.toLinearMap U (W) f →
      ∃! k : U.V →ₗ[ℂ] X.V, U.Intertwines X k ∧ a.comp k = f)
    (hb₁ : ∀ (U : Representations.{0} P) (f : U.V →ₗ[ℂ] Z.V),
      Representations.IntertwinesRestriction (D').incl (R').toCoalgHom.toLinearMap U (W') f →
      ∃! k : U.V →ₗ[ℂ] Y.V, U.Intertwines Y k ∧ b.comp k = f) :
    ∃ I : (F).obj X ≅ Y, b.comp (Representations.linearMap I.hom) = a := by
  have rel := centralDualOrdinaryRestriction_iff P φ θ hi ha hA N N' χ χ' Z ψ j hj hR hL hK
  have hsq : ((F).obj ((F).obj Y)).Intertwines Y LinearMap.id :=
    (dualTransportIntertwines_iff P φ θ hi ha hA hφ hθ ((F).obj Y) Y LinearMap.id).mp
      (Representations.intertwines_id _)
  have back := (rel ((F).obj Y) b).mp
    (pairRestriction_comp_source (D').incl (R').toCoalgHom.toLinearMap
      (X := (F).obj ((F).obj Y)) (X' := Y) (f := LinearMap.id) hb₀ hsq)
  exact centralDualEvaluation_iso P φ θ hi ha hA hφ hθ (V := Z.V) X Y a b
    (hb₁ ((F).obj X) a ((rel X a).mpr ha₀))
    (ha₁ ((F).obj Y) b back) (ha₁ X a ha₀) (hb₁ Y b hb₀)

set_option maxHeartbeats 1200000 in
include hφ hθ in
private theorem involutiveOrdinary_existsIso :
    OrdinaryTransportEvaluation P φ θ hi ha hA hP N N' χ χ' Z :=
  dualOrdinaryReciprocity_iso P φ θ hi ha hA hφ hθ N N' χ χ' Z ψ j hj hR hL hK
    (S) (S') e e'
    (N.parameterEvaluation_intertwinesRestriction hP χ Z)
    (N'.parameterEvaluation_intertwinesRestriction hP χ' Z)
    (N.parameterEvaluation_existsUnique_lift hP χ Z)
    (N'.parameterEvaluation_existsUnique_lift hP χ' Z)

include hφ hθ in
private theorem involutiveOrdinary_prescribedQuotient :
    OrdinaryTransportQuotient P φ θ hi ha hA hP N N' χ χ' Z :=
  quotient_of_transportedEvaluation P φ θ hi ha hA (V := Z.V) (S) (S') (e) (e')
    (involutiveOrdinary_existsIso P φ θ hi ha hA hφ hθ hP N N' χ χ' Z ψ j hj hR hL hK)

end InvolutiveTransport

section SelfTransport
variable {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    (P : GKCoordinates A g) [P.Presentation] (φ : A →ₐc[ℂ] A) (θ : g ≃ₗ⁅ℂ⁆ g)
    (hi : ∀ z, θ (P.inclusion z) = P.inclusion (coordinateTangentMap φ z))
    (ha : ∀ (p : A →ₐ[ℂ] ℂ) (x : g),
      θ (atPoint p P.adjoint x) = atPoint (p.comp φ.toAlgHom) P.adjoint (θ x))
    (hA : AlgebraicPointsSeparate A)

theorem ordinary_preserved_character
    (hφ : Function.Involutive φ) (hθ : Function.Involutive θ)
    (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B l} [L.Presentation] (N : OrdinaryInduction.NormalizedData P L)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} L)
    (j : N.parabolicData.parabolic ≃ₗ⁅ℂ⁆ N.parabolicData.parabolic)
    (hj : ∀ x, θ x.val = (j x).val)
    (hR : N.parabolicData.compact.coordinate.comp φ = N.parabolicData.compact.coordinate)
    (hp : ∀ x, N.parabolicData.projection (j x) = N.parabolicData.projection x)
    (hχ : ∀ x, χ.differential (j x) = χ.differential x) :
    OrdinaryTransportQuotient P φ θ.toLieHom hi ha hA hP N N χ χ Z := by
  refine involutiveOrdinary_prescribedQuotient P φ θ.toLieHom hi ha hA hφ hθ hP
    N N χ χ Z (BialgEquiv.refl ℂ B) j hj ?_ ?_ ?_
  · change _ = (BialgHom.id ℂ B).comp N.parabolicData.compact.coordinate
    rw [BialgHom.id_comp, hR]
  · intro x
    have hd := N.halfDensity_eq_of_conjugate_kernel N θ j hj
      (fun y ↦ by rw [hp]) x
    apply LinearMap.ext
    intro v
    rw [N.parameterFibre_action χ Z, N.parameterFibre_action χ Z, hd, hχ, hp]
  · apply TauCeti.Comodule.ext
    let W := pairCharacterTwist χ (N.inflationFunctor.obj Z)
    change W.coact = (TensorProduct.map LinearMap.id LinearMap.id).comp W.coact
    rw [TensorProduct.map_id, LinearMap.id_comp]

end SelfTransport

private local instance dualOrdinaryRealKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance dualOrdinaryComplexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {r : ℕ}
local notation "A" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
local notation "P₀" => originalSymplecticCartanPair r
local notation "P" => (P₀).pairCoordinates
local notation "Φ" => centralDualCompactCoordinate r
local notation "J" => centralDualLie r
local notation "F" => centralDualFunctor r

section Ordinary

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {L : GKCoordinates B l} [L.Presentation]
    (N N' : OrdinaryInduction.NormalizedData (originalSymplecticCartanPair r).pairCoordinates L)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (χ' : PairCharacter N'.parabolicData.parabolicPair) (Z : Representations.{0} L)


variable (ψ : B ≃ₐc[ℂ] B)
    (j : N'.parabolicData.parabolic ≃ₗ⁅ℂ⁆ N.parabolicData.parabolic)
    (hB : AlgebraicPointsSeparate B)
    (hj : ∀ x : N'.parabolicData.parabolic, centralDualLie r x.val = (j x).val)
    (hR : N'.parabolicData.compact.coordinate.comp (centralDualCompactCoordinate r).toBialgHom =
      ψ.toBialgHom.comp N.parabolicData.compact.coordinate)
    (hL : ∀ x : N'.parabolicData.parabolic,
      (pairCharacterTwist χ' (N'.inflationFunctor.obj Z)).action x =
      (pairCharacterTwist χ (N.inflationFunctor.obj Z)).action (j x))
    (hK : (pairCharacterTwist χ' (N'.inflationFunctor.obj Z)).coaction =
      corestrictRationalComodule ψ.toBialgHom.toCoalgHom
        (pairCharacterTwist χ (N.inflationFunctor.obj Z)).coaction)

include ψ j hB hj hR hL hK

/-- If conjugation identifies the two normalized inducing coefficients,
then it identifies the ordinary inductions by an isomorphism commuting
with their actual compact identity evaluations. -/
theorem centralDualOrdinary_existsIso :
    OrdinaryTransportEvaluation P (Φ).toBialgHom (J).toLieHom
      (centralDualPair_inclusion r) (centralDualPair_adjoint r) (compactCoordinateAlgebraicPointsSeparate r)
      (P₀).preservesBracket N N' χ χ' Z :=
  involutiveOrdinary_existsIso P (Φ).toBialgHom (J).toLieHom
    (centralDualPair_inclusion r) (centralDualPair_adjoint r) (compactCoordinateAlgebraicPointsSeparate r)
    (centralDualCompactCoordinate_involutive r) (centralDualLie_involutive r) (P₀).preservesBracket
    N N' χ χ' Z ψ j hj hR hL hK

/-- The isomorphism of the two actual ordinary inductions transports
the given quotient itself. The equality of morphisms singles out the
chosen quotient at parameter zero. -/
theorem centralDualOrdinary_prescribedQuotient :
    OrdinaryTransportQuotient P (Φ).toBialgHom (J).toLieHom
      (centralDualPair_inclusion r) (centralDualPair_adjoint r) (compactCoordinateAlgebraicPointsSeparate r)
      (P₀).preservesBracket N N' χ χ' Z :=
  involutiveOrdinary_prescribedQuotient P (Φ).toBialgHom (J).toLieHom
    (centralDualPair_inclusion r) (centralDualPair_adjoint r) (compactCoordinateAlgebraicPointsSeparate r)
    (centralDualCompactCoordinate_involutive r) (centralDualLie_involutive r) (P₀).preservesBracket
    N N' χ χ' Z ψ j hj hR hL hK

end Ordinary

end ClassicalFPP.SectionFour
