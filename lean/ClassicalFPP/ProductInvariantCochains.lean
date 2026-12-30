import ClassicalFPP.ProductLieCochainDifferential
import ClassicalFPP.RationalCochainAction
import ClassicalFPP.ExternalTensorInvariants
import ClassicalFPP.ProductRationalCompactIsomorphisms
import ClassicalFPP.ProductPointEquivalence
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section

open ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

set_option quotPrecheck false
set_option maxHeartbeats 660000
namespace ClassicalFPP.LieCochain

section QuotientCoordinates

variable {N T : Type*} [AddCommGroup N] [Module ℂ N] [AddCommGroup T] [Module ℂ T]
  (H : Submodule ℂ N) (L : Submodule ℂ T)

/-- The quotient by the product subspace is the product of the two quotients. -/
def productQuotientEquiv : ((N × T) ⧸ H.prod L) ≃ₗ[ℂ] (N ⧸ H) × (T ⧸ L) := by
  let F := H.mkQ.prodMap L.mkQ
  have hker : H.prod L = LinearMap.ker F := by
    rw [LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ]
  have hsurj : Function.Surjective F := by
    rintro ⟨x, y⟩
    obtain ⟨u, hu⟩ := H.mkQ_surjective x
    obtain ⟨v, hv⟩ := L.mkQ_surjective y
    exact ⟨(u, v), Prod.ext hu hv⟩
  exact (Submodule.quotEquivOfEq _ _ hker).trans (F.quotKerEquivOfSurjective hsurj)

@[simp] theorem productQuotientEquiv_mkQ (z : N × T) :
    productQuotientEquiv H L ((H.prod L).mkQ z) = (H.mkQ z.1, L.mkQ z.2) := by
  change productQuotientEquiv H L (Submodule.Quotient.mk z) = _
  simp only [productQuotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  rfl

end QuotientCoordinates

universe u
variable {A B : Type u} {N T V W : Type*}
  [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
  [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (d₁ : RationalRepresentation A N) (d₂ : RationalRepresentation B T)
  (c₁ : RationalRepresentation A V) (c₂ : RationalRepresentation B W)
  (d : RationalRepresentation (A ⊗[ℝ] B) (N × T))
  (h₁ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
  (h₂ : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
  (h : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))

local notation "Points₁" => WithConv ((ℂ ⊗[ℝ] A) →ₐ[ℂ] ℂ)
local notation "Points₂" => WithConv ((ℂ ⊗[ℝ] B) →ₐ[ℂ] ℂ)
local notation "Points" => WithConv ((ℂ ⊗[ℝ] (A ⊗[ℝ] B)) →ₐ[ℂ] ℂ)
local notation "e" => productPointEquiv A B
local notation "c" => productRationalTensor c₁ c₂
local notation "R" => fun n ↦ pointRepresentation (cochainComodule d (c) h n)
local notation "R₁" => fun n ↦ pointRepresentation (cochainComodule d₁ c₁ h₁ n)
local notation "R₂" => fun n ↦ pointRepresentation (cochainComodule d₂ c₂ h₂ n)
private abbrev externalCochainRepresentation {G H U Y : Type*} [Group G] [Group H]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y]
    (ρ : Representation ℂ G U) (σ : Representation ℂ H Y) :
    Representation ℂ (G × H) (U ⊗[ℂ] Y) :=
  Representation.tprod (ρ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.snd G H))

local notation "Ext[" a "," b "]" =>
  externalCochainRepresentation ((R₁) a) ((R₂) b)

variable (hd : ∀ (p : WithConv ((ℂ ⊗[ℝ] (A ⊗[ℝ] B)) →ₐ[ℂ] ℂ)) (z : N × T),
  atPoint p.ofConv d z = (atPoint (productPointEquiv A B p).1.ofConv d₁ z.1,
    atPoint (productPointEquiv A B p).2.ofConv d₂ z.2))

/-- Exterior multiplication sends invariant cochains of the two
compact factors to invariant cochains of the product. -/
def externalTensorInvariantCochainMap (a b : ℕ) :
    ((R₁) a).invariants ⊗[ℂ] ((R₂) b).invariants →ₗ[ℂ] ((R) (a+b)).invariants := by
  let L := (externalTensorCochainMap a b).comp
    (TensorProduct.map ((R₁) a).invariants.subtype ((R₂) b).invariants.subtype)
  refine L.codRestrict _ fun t p ↦ ?_
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add t s ht hs => simp only [map_add, ht, hs]
  | tmul f g =>
    let p₁ := ((e) p).1
    let p₂ := ((e) p).2
    have hcoef : atPoint p.ofConv (c) = TensorProduct.map
        (atPoint p₁.ofConv c₁) (atPoint p₂.ofConv c₂) := by
      apply TensorProduct.ext'
      intro u v
      rw [TensorProduct.map_tmul]
      exact productRationalTensor_atPoint c₁ c₂ p.ofConv u v
    have hdom : atPoint (p⁻¹).ofConv d =
        (atPoint (p₁⁻¹).ofConv d₁).prodMap (atPoint (p₂⁻¹).ofConv d₂) := by
      apply LinearMap.ext
      intro z
      rw [hd]
      simp only [map_inv, Prod.fst_inv, Prod.snd_inv, LinearMap.prodMap_apply, p₁, p₂]
    have h₁fix : (atPoint p₁.ofConv c₁).compAlternatingMap
        (f.val.compLinearMap (atPoint (p₁⁻¹).ofConv d₁)) = f.val :=
      (cochainComodule_atPoint d₁ c₁ h₁ p₁ a f.val).symm.trans (f.property p₁)
    have h₂fix : (atPoint p₂.ofConv c₂).compAlternatingMap
        (g.val.compLinearMap (atPoint (p₂⁻¹).ofConv d₂)) = g.val :=
      (cochainComodule_atPoint d₂ c₂ h₂ p₂ b g.val).symm.trans (g.property p₂)
    have hL : L (f ⊗ₜ[ℂ] g) = externalTensorCochain a b f.val g.val := by simp [L]
    rw [hL]
    change atPoint p.ofConv (cochainComodule d (c) h (a+b)) (externalTensorCochain a b f.val g.val) =
      externalTensorCochain a b f.val g.val
    rw [cochainComodule_atPoint, hcoef, hdom, externalTensorCochain_natural, h₁fix, h₂fix]

@[simp] theorem externalTensorInvariantCochainMap_tmul (a b : ℕ)
    (f : ((R₁) a).invariants) (g : ((R₂) b).invariants) :
    (externalTensorInvariantCochainMap d₁ d₂ c₁ c₂ d h₁ h₂ h hd a b (f ⊗ₜ[ℂ] g)).val =
      externalTensorCochain a b f.val g.val := by
  change externalTensorCochainMap a b
    (TensorProduct.map ((R₁) a).invariants.subtype ((R₂) b).invariants.subtype
      (f ⊗ₜ[ℂ] g)) = _
  simp

include hd in
/-- The bidegree components carry the exterior tensor actions of the two
compact point groups. -/
theorem productTensorCochainEquiv_atPoint {n : ℕ}
    (p : Points) (f : Cochain (N × T) (V ⊗[ℂ] W) n) (k : ProductCochainIndex n) :
    productTensorCochainEquiv n ((R) n p f) k =
      Ext[k.val.1,k.val.2] ((e) p) (productTensorCochainEquiv n f k) := by
  let a := k.val.1
  let b := k.val.2
  let p₁ := ((e) p).1
  let p₂ := ((e) p).2
  let E := mixedTensorCochainEquiv (N := N) (T := T) (V := V) (D := W) a b
  let x₀ (x : Fin a → N) := fun i ↦ atPoint (p₁⁻¹).ofConv d₁ (x i)
  let y₀ (y : Fin b → T) := fun j ↦ atPoint (p₂⁻¹).ofConv d₂ (y j)
  apply E.injective
  apply AlternatingMap.ext
  intro x
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro y
  change E (productTensorCochainEquiv n ((R) n p f) k) x
    (exteriorPower.ιMulti ℂ b y) =
    E (TensorProduct.map ((R₁) a p₁) ((R₂) b p₂) (productTensorCochainEquiv n f k))
      x (exteriorPower.ιMulti ℂ b y)
  rw [productTensorCochainEquiv_apply_mixed]
  let en := finCongr (Finset.mem_antidiagonal.mp k.property).symm
  let blocks (x : Fin a → N) (y : Fin b → T) :=
    Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘ en
  have hblocks : (fun i ↦ atPoint (p⁻¹).ofConv d (blocks x y i)) = blocks (x₀ x) (y₀ y) := by
    have hb (j : Fin (a + b)) :
        atPoint (p⁻¹).ofConv d (Fin.append (fun i ↦ (x i, 0)) (fun i ↦ (0, y i)) j) =
          Fin.append (fun i ↦ (x₀ x i, 0)) (fun i ↦ (0, y₀ y i)) j := by
      refine Fin.addCases ?_ ?_ j
      · intro i
        simp [hd, map_inv, x₀, p₁, p₂]
      · intro i
        simp [hd, map_inv, y₀, p₁, p₂]
    exact funext fun i ↦ hb (en i)
  have heval (z : Cochain N V a ⊗[ℂ] Cochain T W b) :
      E (TensorProduct.map ((R₁) a p₁) ((R₂) b p₂) z) x (exteriorPower.ιMulti ℂ b y) =
        atPoint p.ofConv (c) (E z (x₀ x) (exteriorPower.ιMulti ℂ b (y₀ y))) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, AlternatingMap.add_apply, LinearMap.add_apply, hz, hw]
    | tmul u v =>
      simp only [TensorProduct.map_tmul, E, mixedTensorCochainEquiv_tmul_apply,
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
      change (atPoint p₁.ofConv (cochainComodule d₁ c₁ h₁ a) u) x ⊗ₜ[ℂ]
        (atPoint p₂.ofConv (cochainComodule d₂ c₂ h₂ b) v) y =
        atPoint p.ofConv (c) (u (x₀ x) ⊗ₜ[ℂ] v (y₀ y))
      rw [cochainComodule_atPoint, cochainComodule_atPoint, productRationalTensor_atPoint]
      rfl
  rw [heval, productTensorCochainEquiv_apply_mixed]
  change (atPoint p.ofConv (cochainComodule d (c) h n) f) (blocks x y) =
    atPoint p.ofConv (c) (f (blocks (x₀ x) (y₀ y)))
  rw [cochainComodule_atPoint]
  exact congrArg (fun v ↦ atPoint p.ofConv (c) (f v)) hblocks

include hd in
/-- In each degree the compact-invariant cochains of the product are
the direct sum, over the bidegrees, of tensors of invariant cochains. -/
def productInvariantCochainEquiv (n : ℕ) :
    ((R) n).invariants ≃ₗ[ℂ]
      ((k : ProductCochainIndex n) →
        ((R₁) k.val.1).invariants ⊗[ℂ] ((R₂) k.val.2).invariants) := by
  let I := ((R) n).invariants
  let J := Submodule.pi Set.univ (fun k : ProductCochainIndex n ↦ Ext[k.val.1,k.val.2].invariants)
  let F := productTensorCochainEquiv (N := N) (T := T) (V := V) (D := W) n
  have hf (f : Cochain (N × T) (V ⊗[ℂ] W) n) : f ∈ I ↔ F f ∈ J := by
    constructor
    · intro hfix
      refine Submodule.mem_pi.mpr fun k _ g ↦ ?_
      obtain ⟨p, rfl⟩ := (e).surjective g
      rw [← productTensorCochainEquiv_atPoint d₁ d₂ c₁ c₂ d h₁ h₂ h hd p f k, hfix p]
    · intro hfix p
      apply F.injective
      funext k
      rw [productTensorCochainEquiv_atPoint d₁ d₂ c₁ c₂ d h₁ h₂ h hd p f k]
      exact (Submodule.mem_pi.mp hfix k (Set.mem_univ k)) ((e) p)
  let E := F.ofSubmodules I J (by
    ext z
    constructor
    · rintro ⟨f, hfix, rfl⟩
      exact (hf f).mp hfix
    · intro hz
      obtain ⟨f, rfl⟩ := F.surjective z
      exact ⟨f, (hf f).mpr hz, rfl⟩)
  let G : J ≃ₗ[ℂ] ((k : ProductCochainIndex n) → Ext[k.val.1,k.val.2].invariants) :=
    { toFun := fun z k ↦ ⟨z.val k, Submodule.mem_pi.mp z.property k (Set.mem_univ k)⟩
      invFun := fun z ↦ ⟨fun k ↦ (z k).val,
        Submodule.mem_pi.mpr fun k _ ↦ (z k).property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact E.trans (G.trans (LinearEquiv.piCongrRight fun k ↦
    (externalTensorInvariantsEquiv ((R₁) k.val.1) ((R₂) k.val.2)).symm))

include hd in
/-- The decomposition of invariant cochains is the restriction of
the decomposition of all cochains. -/
theorem productInvariantCochainEquiv_val (n : ℕ)
    (f : ((R) n).invariants) (k : ProductCochainIndex n) :
    TensorProduct.map ((R₁) k.val.1).invariants.subtype ((R₂) k.val.2).invariants.subtype
      (productInvariantCochainEquiv d₁ d₂ c₁ c₂ d h₁ h₂ h hd n f k) =
        productTensorCochainEquiv n f.val k := by
  let E := productInvariantCochainEquiv d₁ d₂ c₁ c₂ d h₁ h₂ h hd n
  let F := externalTensorInvariantsEquiv ((R₁) k.val.1) ((R₂) k.val.2)
  have hF (t : ((R₁) k.val.1).invariants ⊗[ℂ] ((R₂) k.val.2).invariants) :
      (F t).val = TensorProduct.map ((R₁) k.val.1).invariants.subtype
        ((R₂) k.val.2).invariants.subtype t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => exact externalTensorInvariantsEquiv_tmul _ _ u v
    | add t s ht hs => simp only [map_add, Submodule.coe_add, ht, hs]
  have he : (F (E f k)).val = productTensorCochainEquiv n f.val k := by
    change (F (F.symm _)).val = _
    rw [F.apply_symm_apply]
    rfl
  exact (hF (E f k)).symm.trans he

end ClassicalFPP.LieCochain
