import ClassicalFPP.BernsteinRightAction
import ClassicalFPP.PairHeckeAction
import ClassicalFPP.PairHeckeLocalUnits
import ClassicalFPP.BalancedTensor

noncomputable section

open WithConv
open scoped DirectSum TensorProduct RingTheory.LinearMap

namespace ClassicalFPP.PairHecke

variable {C B ι κ g : Type*} [CommRing C] [HopfAlgebra ℂ C] [CommRing B] [HopfAlgebra ℂ B]
  [DecidableEq ι] [DecidableEq κ] [LieRing g] [LieAlgebra ℂ g]
  (D : ι → TauCeti.Subcoalgebra ℂ C)
  (hD : DirectSum.IsInternal (fun i ↦ (D i).toSubmodule))
  (hDfin : ∀ i, FiniteDimensional ℂ (D i).toSubmodule)
  (S : κ → TauCeti.Subcoalgebra ℂ B)
  (hS : DirectSum.IsInternal (fun i ↦ (S i).toSubmodule))
  (hSfin : ∀ i, FiniteDimensional ℂ (S i).toSubmodule)
  {P : AlgebraicPair C g} {Q : AlgebraicPair B g} (r : AlgebraicPair.CompactRestriction P Q)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)

local notation "𝕌" => UniversalEnvelopingAlgebra ℂ g
local notation "ℋ" => algebra D hD hDfin P hP
local notation "ℋ₀" => algebra S hS hSfin Q hQ
local notation "𝓑" => (CompactHecke.algebra S : Type _)
local notation "W₀" => (weakAlgebra S hS hSfin Q hQ : Type _)
local notation "B⋆" => WithConv (B →ₗ[ℂ] ℂ)
local notation "Aop" => (Module.End ℂ ℋ)ᵐᵒᵖ
local notation "θ₀" => ofTensor S hS hSfin Q hQ
local notation "q₀" => quotient S hS hSfin Q hQ
local notation "ρ" => restrictionRightAction D hD hDfin S hS hSfin r hP hQ

/-- The right action written as a linear family of endomorphisms. -/
def restrictionRightLinear : ℋ₀ →ₗ[ℂ] Module.End ℂ ℋ where
  toFun a := MulOpposite.unop (ρ a)
  map_add' a b := by simp only [map_add, MulOpposite.unop_add]
  map_smul' k a := by simp only [map_smul, MulOpposite.unop_smul, RingHom.id_apply]

local notation "R" => restrictionRightLinear D hD hDfin S hS hSfin r hP hQ
local notation "RE" => rightEnvelopingQuotient D hD hDfin P hP
local notation "RC" => rightCompactQuotient D hD hDfin P hP
local notation "pull" => CompactHecke.pullback r.coordinate.toCoalgHom

theorem restrictionRightLinear_tmul (u : 𝕌) (f : 𝓑) (x : ℋ) :
    R (q₀ (θ₀ (u ⊗ₜ[ℂ] f))) x = RC (pull (f : B⋆)) (RE u x) :=
  congrArg (fun z : Aop ↦ MulOpposite.unop z x)
    (restrictionRightAction_tmul D hD hDfin S hS hSfin r hP hQ u f)

theorem restrictionRightLinear_mul (a b : ℋ₀) (x : ℋ) :
    R (a * b) x = R b (R a x) :=
  congrArg (fun z : Aop ↦ MulOpposite.unop z x) (map_mul ρ a b)

private theorem commute_of_pure {U B O V : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup O] [Module ℂ O] [AddCommGroup V] [Module ℂ V]
    (T : U ⊗[ℂ] B →ₗ[ℂ] O) (hT : Function.Surjective T)
    (right : O →ₗ[ℂ] Module.End ℂ V) (L : Module.End ℂ V) (v : V)
    (h : ∀ u f, right (T (u ⊗ₜ[ℂ] f)) (L v) = L (right (T (u ⊗ₜ[ℂ] f)) v))
    (a : O) : right a (L v) = L (right a v) := by
  obtain ⟨z, rfl⟩ := hT a
  let J := right.comp T
  change J z (L v) = L (J z v)
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]
  | tmul u f => exact h u f

section Commutes
attribute [local irreducible] restrictionRightLinear rightCompactQuotient rightEnvelopingQuotient ofTensor quotient

theorem restrictionRightLinear_left (a : ℋ₀) (x y : ℋ) : R a (x * y) = x * R a y := by
  let qL : W₀ →ₗ[ℂ] ℋ₀ := { toFun := q₀, map_add' := map_add q₀, map_smul' := map_smul q₀ }
  let T : 𝕌 ⊗[ℂ] 𝓑 →ₗ[ℂ] ℋ₀ := qL.comp θ₀
  have hT : Function.Surjective T :=
    (quotient_surjective S hS hSfin Q hQ).comp (ofTensor_surjective S hS hSfin Q hQ)
  let L : Module.End ℂ ℋ := NonUnitalAlgHom.lmul ℂ ℋ x
  refine commute_of_pure (U := 𝕌) (B := 𝓑) (O := ℋ₀) (V := ℋ) T hT R L y (fun u f ↦ ?_) a
  have h₁ := restrictionRightLinear_tmul D hD hDfin S hS hSfin r hP hQ u f (x * y)
  have h₂ := restrictionRightLinear_tmul D hD hDfin S hS hSfin r hP hQ u f y
  exact h₁.trans ((congrArg (RC (pull (f : B⋆)))
    (rightEnvelopingQuotient_left D hD hDfin P hP u x y)).trans
    ((rightCompactQuotient_left D hD hDfin P hP (pull (f : B⋆)) x (RE u y)).trans
      (congrArg (x * ·) h₂.symm)))


end Commutes

variable (X : PairModule Q)

private def sourceActionLinear : ℋ₀ →ₗ[ℂ] Module.End ℂ X.V :=
  let a := action S hS hSfin hQ X
  { toFun := a, map_add' := map_add a, map_smul' := map_smul a }

local notation "ℓ" => sourceActionLinear S hS hSfin hQ X

/-- Degree-zero Bernstein induction, as a module over the Hecke algebra of the larger pair. -/
abbrev bernsteinCarrier := BalancedTensor.Carrier R ℓ

/-- The class of a pure tensor in Bernstein induction. -/
def bernsteinTmul (a : ℋ) (x : X.V) : bernsteinCarrier D hD hDfin S hS hSfin r hP hQ X :=
  BalancedTensor.mk R ℓ a x

/-- The pure Bernstein tensor as a bilinear map of the two factors. -/
def bernsteinTmulLinear :
    ℋ →ₗ[ℂ] X.V →ₗ[ℂ] bernsteinCarrier D hD hDfin S hS hSfin r hP hQ X :=
  TensorProduct.curry (BalancedTensor.relations R ℓ).mkQ

@[simp] theorem bernsteinTmulLinear_apply (a : ℋ) (x : X.V) :
    bernsteinTmulLinear D hD hDfin S hS hSfin r hP hQ X a x =
      bernsteinTmul D hD hDfin S hS hSfin r hP hQ X a x := rfl

set_option maxHeartbeats 650000 in
/-- Right multiplication by a compact factor transfers to the compact action
on the coefficient. -/
theorem bernsteinTmul_rightCompact (a : ℋ) (f : 𝓑) (x : X.V) :
    letI := X.coaction
    bernsteinTmul D hD hDfin S hS hSfin r hP hQ X (RC (pull (f : B⋆)) a) x =
      bernsteinTmul D hD hDfin S hS hSfin r hP hQ X a
        (CompactHecke.comoduleAction X.V (f : B⋆) x) := by
  let _ := X.coaction
  let t := q₀ (θ₀ ((1 : 𝕌) ⊗ₜ[ℂ] f))
  let Uact := UniversalEnvelopingAlgebra.lift ℂ X.action
  let Kact := CompactHecke.comoduleAction X.V (f : B⋆)
  have hr : R t a = RC (pull (f : B⋆)) a :=
    (restrictionRightLinear_tmul D hD hDfin S hS hSfin r hP hQ 1 f a).trans
      (congrArg (RC (pull (f : B⋆))) (rightEnvelopingQuotient_one D hD hDfin P hP a))
  have ha : ℓ t x = Kact x :=
    (LinearMap.congr_fun (action_tmul S hS hSfin hQ X 1 f) x).trans
      (congrArg (fun L : Module.End ℂ X.V ↦ L (Kact x)) Uact.map_one)
  let T := bernsteinTmul D hD hDfin S hS hSfin r hP hQ X
  calc
    _ = T (R t a) x := congrArg (fun a' : ℋ ↦ T a' x) hr.symm
    _ = T a (ℓ t x) := BalancedTensor.mk_balance R ℓ a t x
    _ = _ := congrArg (T a) ha


/-- Left multiplication of the larger Hecke algebra on Bernstein induction. -/
def bernsteinAction : ℋ →ₙₐ[ℂ] Module.End ℂ (bernsteinCarrier D hD hDfin S hS hSfin r hP hQ X) :=
  BalancedTensor.leftAction R ℓ (NonUnitalAlgHom.lmul ℂ ℋ)
    (fun a b y ↦ (restrictionRightLinear_left D hD hDfin S hS hSfin r hP hQ b a y).symm)

theorem bernsteinAction_tmul (a b : ℋ) (x : X.V) :
    bernsteinAction D hD hDfin S hS hSfin r hP hQ X a
      (bernsteinTmul D hD hDfin S hS hSfin r hP hQ X b x) =
    bernsteinTmul D hD hDfin S hS hSfin r hP hQ X (a * b) x := rfl

/-- Every vector in Bernstein induction is fixed by sufficiently large compact idempotents. -/
theorem bernstein_localUnit (x : bernsteinCarrier D hD hDfin S hS hSfin r hP hQ X) :
    ∃ s : Finset ι, ∀ t, s ⊆ t →
      bernsteinAction D hD hDfin S hS hSfin r hP hQ X
        (quotient D hD hDfin P hP (ofTensor D hD hDfin P hP (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t))) x =
      x :=
  BalancedTensor.exists_localUnit_leftAction R ℓ (NonUnitalAlgHom.lmul ℂ ℋ)
    (fun a b y ↦ (restrictionRightLinear_left D hD hDfin S hS hSfin r hP hQ b a y).symm)
    (fun t ↦ quotient D hD hDfin P hP
      (ofTensor D hD hDfin P hP (1 ⊗ₜ[ℂ] CompactHecke.localUnit D hD t)))
    (exists_left_localUnit D hD hDfin P hP) x

variable {Y Z : PairModule Q}

/-- A map of pair modules induces a map on degree-zero Bernstein induction. -/
def bernsteinMap (f : X.V →ₗ[ℂ] Y.V) (hf : X.Intertwines Y f) :
    bernsteinCarrier D hD hDfin S hS hSfin r hP hQ X →ₗ[ℂ]
      bernsteinCarrier D hD hDfin S hS hSfin r hP hQ Y :=
  BalancedTensor.mapRight R ℓ (sourceActionLinear S hS hSfin hQ Y) f
    (fun a v ↦ action_intertwines S hS hSfin hQ X f hf a v)

theorem bernsteinMap_tmul (f : X.V →ₗ[ℂ] Y.V) (hf : X.Intertwines Y f) (a : ℋ) (x : X.V) :
    bernsteinMap D hD hDfin S hS hSfin r hP hQ X f hf
      (bernsteinTmul D hD hDfin S hS hSfin r hP hQ X a x) =
    bernsteinTmul D hD hDfin S hS hSfin r hP hQ Y a (f x) := rfl

theorem bernsteinMap_intertwines (f : X.V →ₗ[ℂ] Y.V) (hf : X.Intertwines Y f) (a : ℋ) :
    (bernsteinMap D hD hDfin S hS hSfin r hP hQ X f hf).comp
      (bernsteinAction D hD hDfin S hS hSfin r hP hQ X a) =
    (bernsteinAction D hD hDfin S hS hSfin r hP hQ Y a).comp
      (bernsteinMap D hD hDfin S hS hSfin r hP hQ X f hf) :=
  BalancedTensor.mapRight_leftAction R ℓ (sourceActionLinear S hS hSfin hQ Y)
    (NonUnitalAlgHom.lmul ℂ ℋ)
    (fun a b y ↦ (restrictionRightLinear_left D hD hDfin S hS hSfin r hP hQ b a y).symm)
    f (fun a v ↦ action_intertwines S hS hSfin hQ X f hf a v) a

theorem bernsteinMap_id (h : X.Intertwines X LinearMap.id) :
    bernsteinMap D hD hDfin S hS hSfin r hP hQ X LinearMap.id h = LinearMap.id :=
  BalancedTensor.hom_ext R ℓ fun _ _ ↦ rfl

theorem bernsteinMap_comp (f : X.V →ₗ[ℂ] Y.V) (hf : X.Intertwines Y f)
    (k : Y.V →ₗ[ℂ] Z.V) (hk : Y.Intertwines Z k) (h : X.Intertwines Z (k.comp f)) :
    bernsteinMap D hD hDfin S hS hSfin r hP hQ X (k.comp f) h =
      (bernsteinMap D hD hDfin S hS hSfin r hP hQ Y k hk).comp
        (bernsteinMap D hD hDfin S hS hSfin r hP hQ X f hf) :=
  BalancedTensor.hom_ext R ℓ fun _ _ ↦ rfl

end ClassicalFPP.PairHecke

