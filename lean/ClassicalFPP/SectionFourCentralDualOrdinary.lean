import ClassicalFPP.SectionFourCharacterRestriction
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
of an intertwiner. The natural isomorphism of the square with the identity
has the identity linear map on every module. -/
private theorem dualTransportIntertwines_iff
    {A g : Type} [CommRing A] [HopfAlgebra ℂ A] [LieRing g] [LieAlgebra ℂ g]
    (P : AlgebraicPair A g) (φ : A →ₐc[ℂ] A) (θ : g →ₗ⁅ℂ⁆ g)
    (hi : ∀ z, θ (P.inclusion z) = P.inclusion (coordinateTangentMap φ z))
    (ha : ∀ (p : A →ₐ[ℂ] ℂ) (x : g),
      θ (atPoint p P.adjoint x) = atPoint (p.comp φ.toAlgHom) P.adjoint (θ x))
    (hA : AlgebraicPointsSeparate A) (hφ : Function.Involutive φ) (hθ : Function.Involutive θ)
    (X Y : PairModule.{0} P) (f : X.V →ₗ[ℂ] Y.V) :
    X.Intertwines ((pairCoordinateTransportFunctor P P φ θ hi ha hA).obj Y) f ↔
      ((pairCoordinateTransportFunctor P P φ θ hi ha hA).obj X).Intertwines Y f := by
  let F := pairCoordinateTransportFunctor P P φ θ hi ha hA
  let T : F ⋙ F ≅ 𝟭 (PairModule.{0} P) :=
    pairCoordinateTransportCompIso P P φ θ (ψ := φ) (i := θ) hi ha hA hi ha hA
      (DFunLike.ext _ _ hφ) (LieHom.ext hθ)
  constructor
  · intro h
    let a : X ⟶ F.obj Y := PairModule.ofMap f h
    exact PairModule.morphism_intertwines (F.map a ≫ T.hom.app Y)
  · intro h
    let a : F.obj X ⟶ Y := PairModule.ofMap f h
    exact PairModule.morphism_intertwines (T.inv.app X ≫ F.map a)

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
    (P : AlgebraicPair A g) (φ : A →ₐc[ℂ] A) (θ : g →ₗ⁅ℂ⁆ g)
    (hi : ∀ z, θ (P.inclusion z) = P.inclusion (coordinateTangentMap φ z))
    (ha : ∀ (p : A →ₐ[ℂ] ℂ) (x : g),
      θ (atPoint p P.adjoint x) = atPoint (p.comp φ.toAlgHom) P.adjoint (θ x))
    (hA : AlgebraicPointsSeparate A) (hφ : Function.Involutive φ) (hθ : Function.Involutive θ)

local notation "F" => pairCoordinateTransportFunctor P P φ θ hi ha hA

include hφ hθ in
/-- Two lifts through the inducing evaluations are inverse as soon as
each evaluation has a unique endomorphism over itself. -/
private theorem centralDualEvaluation_iso {V : Type} [AddCommGroup V] [Module ℂ V]
    (X Y : PairModule.{0} P) (a : X.V →ₗ[ℂ] V) (b : Y.V →ₗ[ℂ] V)
    (hf : ∃! f : X.V →ₗ[ℂ] Y.V, ((F).obj X).Intertwines Y f ∧ b.comp f = a)
    (hg : ∃! g : Y.V →ₗ[ℂ] X.V, ((F).obj Y).Intertwines X g ∧ a.comp g = b)
    (hx : ∃! f : X.V →ₗ[ℂ] X.V, X.Intertwines X f ∧ a.comp f = a)
    (hy : ∃! g : Y.V →ₗ[ℂ] Y.V, Y.Intertwines Y g ∧ b.comp g = b) :
    ∃ I : (F).obj X ≅ Y, b.comp (PairModule.linearMap I.hom) = a := by
  obtain ⟨f, hfx, hfa⟩ := hf.exists
  obtain ⟨g, hgy, hgb⟩ := hg.exists
  have hgf : g.comp f = LinearMap.id := by
    apply hx.unique
    · exact ⟨PairModule.intertwines_comp (Y := (F).obj Y) (f := f) (k := g) hgy ((dualTransportIntertwines_iff P φ θ hi ha hA hφ hθ X Y f).mpr hfx),
        (congrArg (fun k : Y.V →ₗ[ℂ] V ↦ k.comp f) hgb).trans hfa⟩
    · exact ⟨PairModule.intertwines_id X, LinearMap.comp_id _⟩
  have hfg : f.comp g = LinearMap.id := by
    apply hy.unique
    · exact ⟨PairModule.intertwines_comp (Y := (F).obj X) (f := g) (k := f) hfx ((dualTransportIntertwines_iff P φ θ hi ha hA hφ hθ Y X g).mpr hgy),
        (congrArg (fun k : X.V →ₗ[ℂ] V ↦ k.comp g) hfa).trans hgb⟩
    · exact ⟨PairModule.intertwines_id Y, LinearMap.comp_id _⟩
  exact ⟨PairModule.isoOfLinearEquiv (X := (F).obj X) (Y := Y) (LinearEquiv.ofLinearMap f g hfg hgf) hfx, hfa⟩

variable (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {L : AlgebraicPair B l}
    (N N' : OrdinaryInduction.NormalizedData P L)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (χ' : PairCharacter N'.parabolicData.parabolicPair) (Z : PairModule.{0} L)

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

/-- Transport preserves the identity evaluation on each induced module. -/
abbrev OrdinaryTransportEvaluation : Prop :=
    ∃ I : (F).obj (S) ≅ (S'), (e').comp (PairModule.linearMap I.hom) = e

/-- The isomorphism of induced modules also transports the chosen quotient. -/
abbrev OrdinaryTransportQuotient : Prop :=
  ∀ {Y : PairModule.{0} P} (q : (S) ⟶ Y), Function.Surjective (PairModule.linearMap q) →
    ∃ (I : (F).obj (S) ≅ (S')) (q' : (S') ⟶ (F).obj Y),
      (e').comp (PairModule.linearMap I.hom) = e ∧
      Function.Surjective (PairModule.linearMap q') ∧ I.hom ≫ q' = (F).map q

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
    (X : PairModule.{0} P) (f : X.V →ₗ[ℂ] Z.V) :
    PairModule.IntertwinesRestriction (D').incl (R').toCoalgHom.toLinearMap ((F).obj X) (W') f ↔
      PairModule.IntertwinesRestriction (D).incl (R).toCoalgHom.toLinearMap X (W) f :=
  and_congr
    (dualRestrictionAction_iff (V := X.V) (U := Z.V) θ (D).incl (D').incl j j.surjective hj
      X.action (W).action (W').action hL f)
    (dualRestrictionCompact_iff (V := X.V) (U := Z.V) φ ψ R R' hR
      X.coaction (W).coaction (W').coaction hK f)

include hφ hθ in
/-- The two universal evaluation properties suffice for transport. -/
private theorem dualOrdinaryReciprocity_iso (X Y : PairModule.{0} P)
    (a : X.V →ₗ[ℂ] Z.V) (b : Y.V →ₗ[ℂ] Z.V)
    (ha₀ : PairModule.IntertwinesRestriction (D).incl (R).toCoalgHom.toLinearMap X (W) a)
    (hb₀ : PairModule.IntertwinesRestriction (D').incl (R').toCoalgHom.toLinearMap Y (W') b)
    (ha₁ : ∀ (U : PairModule.{0} P) (f : U.V →ₗ[ℂ] Z.V),
      PairModule.IntertwinesRestriction (D).incl (R).toCoalgHom.toLinearMap U (W) f →
      ∃! k : U.V →ₗ[ℂ] X.V, U.Intertwines X k ∧ a.comp k = f)
    (hb₁ : ∀ (U : PairModule.{0} P) (f : U.V →ₗ[ℂ] Z.V),
      PairModule.IntertwinesRestriction (D').incl (R').toCoalgHom.toLinearMap U (W') f →
      ∃! k : U.V →ₗ[ℂ] Y.V, U.Intertwines Y k ∧ b.comp k = f) :
    ∃ I : (F).obj X ≅ Y, b.comp (PairModule.linearMap I.hom) = a := by
  have rel := centralDualOrdinaryRestriction_iff P φ θ hi ha hA N N' χ χ' Z ψ j hj hR hL hK
  have hsq : ((F).obj ((F).obj Y)).Intertwines Y LinearMap.id :=
    (dualTransportIntertwines_iff P φ θ hi ha hA hφ hθ ((F).obj Y) Y LinearMap.id).mp
      (PairModule.intertwines_id _)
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
    OrdinaryTransportQuotient P φ θ hi ha hA hP N N' χ χ' Z := by
  intro Y q hq
  obtain ⟨I, hI⟩ := involutiveOrdinary_existsIso P φ θ hi ha hA hφ hθ hP N N' χ χ' Z ψ j hj hR hL hK
  refine ⟨I, I.inv ≫ (F).map q, hI, ?_, I.hom_inv_id_assoc _⟩
  rw [PairModule.linearMap_comp]
  exact hq.comp (PairModule.forgetLinear.mapIso I.symm).toLinearEquiv.surjective

end InvolutiveTransport

private local instance dualOrdinaryRealKilling (r : ℕ) :
    IsKilling ℝ (LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_sp
private local instance dualOrdinaryComplexKilling (r : ℕ) :
    IsKilling ℂ (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) := isKilling_complexification

variable {r : ℕ}
local notation "A" => (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)
local notation "P₀" => originalSymplecticCartanPair r
local notation "P" => (P₀).algebraicPair
local notation "Φ" => centralDualCompactCoordinate r
local notation "J" => centralDualLie r
local notation "F" => centralDualFunctor r

section Ordinary

variable {B l : Type} [CommRing B] [HopfAlgebra ℂ B] [LieRing l] [LieAlgebra ℂ l]
    {L : AlgebraicPair B l}
    (N N' : OrdinaryInduction.NormalizedData (originalSymplecticCartanPair r).algebraicPair L)
    (χ : PairCharacter N.parabolicData.parabolicPair)
    (χ' : PairCharacter N'.parabolicData.parabolicPair) (Z : PairModule.{0} L)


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

section SplitLines

local notation "Q" => zeroSplitParabolic r
local notation "N" => zeroOrdinaryNormalizedData r
local notation "σ" => zeroSignRestriction r
local notation "γ" => zeroSignCartanPair r
local notation "B" => ZeroSignCoordinateAlgebra r

private theorem centralDual_splitParabolic_mem {z : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ}
    (hz : z ∈ Q) : J z ∈ Q := by
  rw [zeroSplitParabolic_mem r] at hz ⊢
  rw [centralDualLie_matrix, centralDualMatrix_blocks]
  intro i j hij
  have h := hz i j hij
  cases i <;> cases j
  · exact h
  · exact (congrArg Neg.neg h).trans neg_zero
  · exact (congrArg Neg.neg h).trans neg_zero
  · exact h

/-- The real sign involution preserves the original minimal split
parabolic and all its finite compact inducing characters. -/
def centralDual_splitParabolicEquiv : Q ≃ₗ⁅ℂ⁆ Q where
  toFun x := ⟨J x.val, centralDual_splitParabolic_mem x.property⟩
  invFun x := ⟨J x.val, centralDual_splitParabolic_mem x.property⟩
  left_inv x := Subtype.ext (centralDualLie_involutive r x.val)
  right_inv x := Subtype.ext (centralDualLie_involutive r x.val)
  map_add' x y := Subtype.ext (map_add J x.val y.val)
  map_smul' z x := Subtype.ext (map_smul J z x.val)
  map_lie' {x y} := Subtype.ext (LieEquiv.map_lie J x.val y.val)

private theorem centralDual_zeroSignRestriction :
    (σ).comp (Φ).toBialgHom = σ := by
  have h : (σ).toAlgHom.comp (Φ).toAlgEquiv.toAlgHom = (σ).toAlgHom := by
    apply compactComplexCoordinate_ext r
    change ((compactComplexDefiningMatrix r).map Φ).map (σ) =
      (compactComplexDefiningMatrix r).map (σ)
    rw [centralDualCompactCoordinate_matrix, centralDualMatrix_map]
    change centralDualMatrix r ((compactComplexDefiningMatrix r).map (zeroSignRestrictionAlgHom r)) =
      (compactComplexDefiningMatrix r).map (zeroSignRestrictionAlgHom r)
    rw [zeroSignRestrictionAlgHom_matrix, zeroSignMatrix_diagonal, centralDualMatrix_diagonal]
  exact DFunLike.ext _ _ (AlgHom.congr_fun h)

theorem centralDual_splitProjection (x : Q) :
    zeroSplitProjection r (centralDual_splitParabolicEquiv x) = zeroSplitProjection r x := by
  funext i
  change (symplecticComplexification (J x.val)).val (.inl i) (.inl i) =
    (symplecticComplexification x.val).val (.inl i) (.inl i)
  rw [centralDualLie_matrix, centralDualMatrix_blocks] <;> rfl

/-- On the line-only principal series the ordinary split character,
compact signs, and half-density are all retained. This assertion
compares the original principal series at the very same parameter. -/
theorem centralDual_zeroPrincipal_prescribedQuotient (Z : PairModule.{0} (γ))
    (ν : Module.Dual ℂ (Fin r → ℂ)) :
    OrdinaryTransportQuotient P (Φ).toBialgHom (J).toLieHom
      (centralDualPair_inclusion r) (centralDualPair_adjoint r) (compactCoordinateAlgebraicPointsSeparate r)
      (P₀).preservesBracket (N) (N) (zeroSplitParameterCharacter r ν) (zeroSplitParameterCharacter r ν) Z := by
  let j := centralDual_splitParabolicEquiv (r := r)
  let χ := zeroSplitParameterCharacter r ν
  intro Y
  refine centralDualOrdinary_prescribedQuotient (Y := Y) (N) (N) χ χ Z
    (BialgEquiv.refl ℂ B) j (zeroSign_algebraicPointsSeparate r) (fun _ ↦ rfl) ?_ ?_ ?_
  · change (σ).comp (Φ).toBialgHom = (BialgHom.id ℂ B).comp (σ)
    rw [BialgHom.id_comp, centralDual_zeroSignRestriction]
  · intro x
    apply LinearMap.ext
    intro v
    rw [(N).parameterFibre_action χ Z, (N).parameterFibre_action χ Z]
    have hd := (N).halfDensity_eq_of_conjugate_kernel (N) J j (fun _ ↦ rfl)
      (fun _ ↦ Iff.rfl) x
    have hν : χ.differential (j x) = χ.differential x := congrArg ν (centralDual_splitProjection x)
    rw [hd]
    exact congrArg (fun t : ℂ ↦ Z.action ((N).parabolicData.projection x) v +
      ((N).halfDensity.differential x + t) • (show Z.V from v)) hν.symm
  · rw [(N).parameterFibre_coaction_eq χ Z (by rfl)]
    apply TauCeti.Comodule.ext
    change Z.coact = (TensorProduct.map LinearMap.id LinearMap.id).comp Z.coact
    rw [TensorProduct.map_id, LinearMap.id_comp]

end SplitLines

section MixedFrame

/-- In the mixed frame use the same dual orientation followed by the
inner automorphism of the central compact point. This representative
fixes the actual mixed split Cartan pointwise. -/
def centralDualMixedLie (r : ℕ) :
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) ≃ₗ⁅ℂ⁆
    (ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :=
  (centralDualLie r).trans (complexificationLieEquiv (originalSymplecticCartanPair r).theta)

theorem centralDualMixedLie_split (s : ℕ) (hs : 2 * s ≤ r) (d : centralSplitFunctions s hs) :
    centralDualMixedLie r ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d) =
      (1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d := by
  let X := centralRealSplitLinear s hs d
  have hdual : centralDualRealLie r X = -X := by
    apply Subtype.ext
    rw [centralDualRealLie_matrix]
    change centralDualMatrix r
      (RealMixedCartan.splitElement (centralPairedMatrix s hs) (Matrix.diagonal d.val)) = _
    rw [centralDualMatrix_blocks]
    let T := Matrix.diagonal d.val * centralPairedMatrix s hs
    change Matrix.fromBlocks 0 (-T) (-T) 0 = -Matrix.fromBlocks 0 T T 0
    rw [Matrix.fromBlocks_neg, neg_zero]
  have hθ : (originalSymplecticCartanPair r).theta X = -X := by
    apply Subtype.ext
    change -(centralRealSplitLinear s hs d).val.transpose = -(centralRealSplitLinear s hs d).val
    rw [centralRealSplitLinear_transpose s hs d]
  change centralDualMixedLie r ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] X
  rw [centralDualMixedLie, LieEquiv.trans_apply, centralDualLie, complexificationLieEquiv_tmul,
    hdual, complexificationLieEquiv_tmul, map_neg, hθ, neg_neg]

theorem centralDualMixedLie_eq_compactAdjoint (z : ℂ ⊗[ℝ] LieAlgebra.Symplectic.sp (Fin r) ℝ) :
    centralDualMixedLie r z =
      atPoint (originalCartanCompactPoint r).ofConv (P).adjoint (centralDualLie r z) :=
  (originalCartanCompactPoint_adjoint r (centralDualLie r z)).symm

theorem centralDualMixed_frame_matrix (s : ℕ) (hs : 2 * s ≤ r) :
    ((centralRealCartanChange s hs)⁻¹).val *
      (Matrix.J (Fin r) ℝ * symplecticSignMatrix (Fin r) ℝ) *
        (centralRealCartanChange s hs).val =
      Matrix.fromBlocks (centralPairedMatrix s hs) 0 0 (-(centralPairedMatrix s hs)) := by
  rw [centralRealCartanChange, RealMixedCartan.element_inverse]
  change RealMixedCartan.reverse (centralPairedMatrix s hs) *
    (Matrix.J (Fin r) ℝ * symplecticSignMatrix (Fin r) ℝ) *
      RealMixedCartan.change (centralPairedMatrix s hs) = _
  let M := centralPairedMatrix s hs
  have hM : M * M = 1 := centralPairedMatrix_square s hs
  have hJ : Matrix.J (Fin r) ℝ * symplecticSignMatrix (Fin r) ℝ =
      RealMixedCartan.splitElement M M := by
    simp only [Matrix.J, symplecticSignMatrix, RealMixedCartan.splitElement, hM,
      Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.mul_neg, Matrix.neg_mul, neg_zero, neg_neg, zero_add, add_zero]
  rw [hJ, ← RealMixedCartan.conjugate_split M M hM rfl, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, RealMixedCartan.reverse_mul_change M hM, Matrix.one_mul,
    Matrix.mul_assoc, RealMixedCartan.reverse_mul_change M hM, Matrix.mul_one] <;> rfl

/-- The representative fixing the mixed split torus preserves the
parabolic of every actual real mixed split grading. -/
def centralDualMixedParabolicEquiv (s : ℕ) (hs : 2 * s ≤ r) (d : centralSplitFunctions s hs) :
    nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d) ≃ₗ⁅ℂ⁆
      nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d) :=
  (centralDualMixedLie r).ofSubalgebras
    (nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d))
    (nonnegativeAdjointSubalgebra ((1 : ℂ) ⊗ₜ[ℝ] centralRealSplitLinear s hs d)) (by
    rw [map_nonnegativeAdjoint_eq, centralDualMixedLie_split])

end MixedFrame

end ClassicalFPP.SectionFour
