import AlgebraicFPP.InvariantCochainTransport
import AlgebraicFPP.ProductRelativeSpace
import ClassicalFPP.ProductRelativeQuotient
import ClassicalFPP.RelativePairCochainDescent

/-! Exterior multiplication and its differential on relative cochains of algebraic pairs. -/

noncomputable section

open TauCeti.Comodule ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxRecDepth 3600
attribute [local instance 100] LieRing.ofAssociativeRing
set_option maxHeartbeats 3800000
set_option Elab.async false
attribute [local instance 2000] quotientPointBialgebra

section AdjointAction

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B] [LieRing g] [LieAlgebra ℂ g]
  [FiniteDimensional ℂ g]
  (H : LieSubalgebra ℂ g) (P : GKCoordinates B g) [P.Presentation] (Q : GKCoordinates B H) [Q.Presentation]
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hi : (H.incl.toLinearMap.rTensor B).comp Q.adjoint.coact = P.adjoint.coact.comp H.incl.toLinearMap)
  (hB : AlgebraicPointsSeparate B)
  (hinc : H.incl.comp Q.inclusion = P.inclusion)
  (hder : AdjointDifferential P) (Y : Representations.{u} P)

private theorem memWithAdjoint {n : ℕ} (f : Cochain g Y.V n)
    (hhor : ∀ (v : Fin n → g) (k : Fin n), v k ∈ H → f v = 0)
    (hfix : ∀ (p : WithConv (B →ₐ[ℂ] ℂ)) (v : Fin n → g),
        atPoint p.ofConv Y.coaction (f v) = f (fun k ↦ atPoint p.ofConv P.adjoint (v k))) :
    f ∈ relativePairCochains H P Q hP hi hB hinc hder Y n :=
  mem_relativePairCochains_of_horizontal_invariant H P Q hP hi hB hinc hder Y f hhor
    ((cochainComodule_invariant_iff P.adjoint Y.coaction hB n f).mpr hfix)

private abbrev descentWithAdjoint (n : ℕ) :=
  quotientInvariantCochainEquiv H P Q hP hi hB hinc hder Y n

private abbrev descentWithAdjoint_apply (n : ℕ) :=
  quotientInvariantCochainEquiv_apply H P Q hP hi hB hinc hder Y n

private abbrev dWithAdjoint (hs : Function.Surjective Q.inclusion) (n : ℕ) :=
  relativePairCochainDifferential H P Q hP hi hB hinc hder Y hs n

end AdjointAction

set_option allowUnsafeReducibility true in
attribute [local irreducible] productPairCoordinates

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [FiniteDimensional ℂ g] [FiniteDimensional ℂ h]
  (H : LieSubalgebra ℂ g) (L : LieSubalgebra ℂ h)
  (P₁ : GKCoordinates (ℂ ⊗[ℝ] A) g) [P₁.Presentation] (P₂ : GKCoordinates (ℂ ⊗[ℝ] B) h) [P₂.Presentation]
  (Q₁ : GKCoordinates (ℂ ⊗[ℝ] A) H) [Q₁.Presentation] (Q₂ : GKCoordinates (ℂ ⊗[ℝ] B) L) [Q₂.Presentation]

local notation "C₁" => ℂ ⊗[ℝ] A
local notation "C₂" => ℂ ⊗[ℝ] B
local notation "C" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "J" => productSubalgebra H L
local notation "P" => productPairCoordinates P₁ P₂

variable (Q : GKCoordinates (ℂ ⊗[ℝ] (A ⊗[ℝ] B)) (productSubalgebra H L)) [Q.Presentation]
  (hb₁ : EnvelopingCoaction.PreservesBracket P₁.adjoint)
  (hb₂ : EnvelopingCoaction.PreservesBracket P₂.adjoint)
  (hb : EnvelopingCoaction.PreservesBracket (productPairCoordinates P₁ P₂).adjoint)
  (hi₁ : (H.incl.toLinearMap.rTensor (ℂ ⊗[ℝ] A)).comp Q₁.adjoint.coact =
    P₁.adjoint.coact.comp H.incl.toLinearMap)
  (hi₂ : (L.incl.toLinearMap.rTensor (ℂ ⊗[ℝ] B)).comp Q₂.adjoint.coact =
    P₂.adjoint.coact.comp L.incl.toLinearMap)
  (hi : ((productSubalgebra H L).incl.toLinearMap.rTensor (ℂ ⊗[ℝ] (A ⊗[ℝ] B))).comp Q.adjoint.coact =
    (productPairCoordinates P₁ P₂).adjoint.coact.comp (productSubalgebra H L).incl.toLinearMap)
  (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A)) (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
  (hc₁ : H.incl.comp Q₁.inclusion = P₁.inclusion)
  (hc₂ : L.incl.comp Q₂.inclusion = P₂.inclusion)
  (hc : (productSubalgebra H L).incl.comp Q.inclusion = (productPairCoordinates P₁ P₂).inclusion)
  (hd₁ : AdjointDifferential (E := ℂ ⊗[ℝ] A) (l := g) P₁)
  (hd₂ : AdjointDifferential (E := ℂ ⊗[ℝ] B) (l := h) P₂)
  (hd : AdjointDifferential (E := ℂ ⊗[ℝ] (A ⊗[ℝ] B)) (l := g × h) (productPairCoordinates P₁ P₂))
  (X : Representations.{u} P₁) (Y : Representations.{u} P₂)

local notation "XY" => productPairTensor P₁ P₂ hC X Y
local notation "Rel₁" => relativePairCochains H P₁ Q₁ hb₁ hi₁ hA hc₁ hd₁ X
local notation "Rel₂" => relativePairCochains L P₂ Q₂ hb₂ hi₂ hB hc₂ hd₂ Y
local notation "Rel" => relativeProductSpace (J) P₁ P₂ Q hb hi hC hc hd X Y

private theorem externalTensorRelativeCochain_mem {a b : ℕ} (f : Rel₁ a) (k : Rel₂ b) :
    externalTensorCochain a b f.val k.val ∈ Rel (a + b) := by
  apply memWithAdjoint (B := C) (g := g × h) (J) (P) Q hb hi hC hc (hd) (XY)
  · obtain ⟨s, hs⟩ := H.toSubmodule.mkQ.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr H.toSubmodule.mkQ_surjective)
    obtain ⟨t, ht⟩ := L.toSubmodule.mkQ.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr L.toSubmodule.mkQ_surjective)
    have hf := cochain_eq_pullback_of_horizontal H.toSubmodule s (LinearMap.congr_fun hs) f.val
      (relativePairCochain_horizontal H P₁ Q₁ hb₁ hi₁ hA hc₁ hd₁ X f)
    have hk := cochain_eq_pullback_of_horizontal L.toSubmodule t (LinearMap.congr_fun ht) k.val
      (relativePairCochain_horizontal L P₂ Q₂ hb₂ hi₂ hB hc₂ hd₂ Y k)
    have he := externalTensorCochain_natural a b (f.val.compLinearMap s) (k.val.compLinearMap t)
      H.toSubmodule.mkQ L.toSubmodule.mkQ (LinearMap.id : X.V →ₗ[ℂ] X.V)
      (LinearMap.id : Y.V →ₗ[ℂ] Y.V)
    intro v i hv
    rw [← hf, ← hk, TensorProduct.map_id] at he
    have hiX : LinearMap.id.compAlternatingMap f.val = f.val := AlternatingMap.ext fun _ ↦ rfl
    have hiY : LinearMap.id.compAlternatingMap k.val = k.val := AlternatingMap.ext fun _ ↦ rfl
    rw [hiX, hiY] at he
    rw [← he]
    have hv' : (H.toSubmodule.mkQ.prodMap L.toSubmodule.mkQ) (v i) = 0 :=
      Prod.ext ((Submodule.Quotient.mk_eq_zero H.toSubmodule).mpr hv.1)
        ((Submodule.Quotient.mk_eq_zero L.toSubmodule).mpr hv.2)
    change (externalTensorCochain a b (f.val.compLinearMap s) (k.val.compLinearMap t))
      ((H.toSubmodule.mkQ.prodMap L.toSubmodule.mkQ) ∘ v) = 0
    exact (externalTensorCochain a b (f.val.compLinearMap s) (k.val.compLinearMap t)).map_coord_zero i hv'
  · intro p v
    let p₁ := p.ofConv.comp (productCoordinateInl A B).toAlgHom
    let p₂ := p.ofConv.comp (productCoordinateInr A B).toAlgHom
    have hdom : atPoint p.ofConv (P).adjoint =
        (atPoint p₁ P₁.adjoint).prodMap (atPoint p₂ P₂.adjoint) :=
      LinearMap.ext (product_adjoint_atPoint P₁ P₂ p.ofConv)
    have hcoef : atPoint p.ofConv (XY).coaction =
        TensorProduct.map (atPoint p₁ X.coaction) (atPoint p₂ Y.coaction) := by
      apply TensorProduct.ext'
      intro x y
      exact (productPairTensor_atPoint P₁ P₂ hC X Y p.ofConv x y).trans
        (TensorProduct.map_tmul (atPoint p₁ X.coaction) (atPoint p₂ Y.coaction) x y).symm
    have hf := (cochainComodule_invariant_iff P₁.adjoint X.coaction hA a f.val).mp
      (relativePairCochain_invariant H P₁ Q₁ hb₁ hi₁ hA hc₁ hd₁ X f) (toConv p₁)
    have hk := (cochainComodule_invariant_iff P₂.adjoint Y.coaction hB b k.val).mp
      (relativePairCochain_invariant L P₂ Q₂ hb₂ hi₂ hB hc₂ hd₂ Y k) (toConv p₂)
    have hf' : (atPoint p₁ X.coaction).compAlternatingMap f.val =
        f.val.compLinearMap (atPoint p₁ P₁.adjoint) := AlternatingMap.ext hf
    have hk' : (atPoint p₂ Y.coaction).compAlternatingMap k.val =
        k.val.compLinearMap (atPoint p₂ P₂.adjoint) := AlternatingMap.ext hk
    have he := externalTensorCochain_natural a b f.val k.val (LinearMap.id : g →ₗ[ℂ] g)
      (LinearMap.id : h →ₗ[ℂ] h) (atPoint p₁ X.coaction) (atPoint p₂ Y.coaction)
    have he' := externalTensorCochain_natural a b f.val k.val
      (atPoint p₁ P₁.adjoint) (atPoint p₂ P₂.adjoint)
      (LinearMap.id : X.V →ₗ[ℂ] X.V) (LinearMap.id : Y.V →ₗ[ℂ] Y.V)
    rw [TensorProduct.map_id] at he'
    rw [hdom, hcoef]
    change ((TensorProduct.map (atPoint p₁ X.coaction) (atPoint p₂ Y.coaction)).compAlternatingMap
      (externalTensorCochain a b f.val k.val)) v =
      ((externalTensorCochain a b f.val k.val).compLinearMap
        ((atPoint p₁ P₁.adjoint).prodMap (atPoint p₂ P₂.adjoint))) v
    exact congrArg (fun z : Cochain (g × h) (X.V ⊗[ℂ] Y.V) (a+b) ↦ z v)
      ((show _ = _ from he).trans ((congrArg₂ (externalTensorCochain a b) hf' hk').trans he'.symm))

/-- Exterior multiplication on the actual relative pair cochain spaces. -/
def externalTensorRelativeCochain (a b : ℕ) : Rel₁ a ⊗[ℂ] Rel₂ b →ₗ[ℂ] Rel (a + b) := by
  let m := (externalTensorCochainMap a b).comp (TensorProduct.map (Rel₁ a).subtype (Rel₂ b).subtype)
  refine m.codRestrict _ fun z ↦ ?_
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact (Rel (a+b)).zero_mem
  | add x y hx hy => rw [map_add]; exact (Rel (a+b)).add_mem hx hy
  | tmul f k =>
    change externalTensorCochainMap a b (f.val ⊗ₜ[ℂ] k.val) ∈ Rel (a+b)
    rw [externalTensorCochainMap_tmul]
    exact externalTensorRelativeCochain_mem H L P₁ P₂ Q₁ Q₂ Q hb₁ hb₂ hb hi₁ hi₂ hi
      hA hB hC hc₁ hc₂ hc hd₁ hd₂ hd X Y f k

@[simp] theorem externalTensorRelativeCochain_tmul (a b : ℕ) (f : Rel₁ a) (k : Rel₂ b) :
    (externalTensorRelativeCochain H L P₁ P₂ Q₁ Q₂ Q hb₁ hb₂ hb hi₁ hi₂ hi
      hA hB hC hc₁ hc₂ hc hd₁ hd₂ hd X Y a b (f ⊗ₜ[ℂ] k)).val =
      externalTensorCochain a b f.val k.val := externalTensorCochainMap_tmul a b f.val k.val

/-- The relative cochains of the product decompose into the tensor products of
relative cochains in complementary degrees. -/
def productRelativeCochainEquiv (n : ℕ) :
    Rel n ≃ₗ[ℂ] ((k : ProductCochainIndex n) → Rel₁ k.val.1 ⊗[ℂ] Rel₂ k.val.2) := by
  let e := productQuotientEquiv H.toSubmodule L.toSubmodule
  let q := quotientAdjointComodule (J) (P) Q hi hC
  let q' := transport q e.symm
  let F' := invariantCochainTransport («C» := C) (V := X.V ⊗[ℂ] Y.V)
    e q (XY).coaction (productRationalTensor (A₁ := A) (A₂ := B) X.coaction Y.coaction)
    (productPairTensor_coaction P₁ P₂ hC X Y) hC n
  let E := descentWithAdjoint (B := C) (g := g × h) (J) (P) Q hb hi hC hc (hd) (XY) n
  let E₁ := quotientInvariantCochainEquiv H P₁ Q₁ hb₁ hi₁ hA hc₁ hd₁ X
  let E₂ := quotientInvariantCochainEquiv L P₂ Q₂ hb₂ hi₂ hB hc₂ hd₂ Y
  let I := productInvariantCochainEquiv
    (quotientAdjointComodule H P₁ Q₁ hi₁ hA) (quotientAdjointComodule L P₂ Q₂ hi₂ hB)
    X.coaction Y.coaction q' hA hB hC
    (productQuotientAdjoint_atPoint H L P₁ P₂ Q₁ Q₂ Q hi₁ hi₂ hi hA hB hC) n
  exact E.symm.trans (F'.trans (I.trans (LinearEquiv.piCongrRight fun k ↦
    TensorProduct.congr (E₁ k.val.1) (E₂ k.val.2))))

/-- Each component of the relative decomposition is restriction to arguments
from the two Lie algebra factors in the corresponding bidegree. -/
theorem productRelativeCochainEquiv_apply_mixed {n : ℕ} (f : Rel n) (k : ProductCochainIndex n)
    (x : Fin k.val.1 → g) (y : Fin k.val.2 → h) :
    mixedTensorCochainEquiv k.val.1 k.val.2
      (TensorProduct.map (Rel₁ k.val.1).subtype (Rel₂ k.val.2).subtype
        (productRelativeCochainEquiv H L P₁ P₂ Q₁ Q₂ Q hb₁ hb₂ hb hi₁ hi₂ hi
          hA hB hC hc₁ hc₂ hc hd₁ hd₂ hd X Y n f k))
      x (exteriorPower.ιMulti ℂ k.val.2 y) =
    f.val (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘
      finCongr (Finset.mem_antidiagonal.mp k.property).symm) := by
  let e := productQuotientEquiv H.toSubmodule L.toSubmodule
  let q := quotientAdjointComodule (J) (P) Q hi hC
  let q' := transport q e.symm
  let q₁ := quotientAdjointComodule H P₁ Q₁ hi₁ hA
  let q₂ := quotientAdjointComodule L P₂ Q₂ hi₂ hB
  let E := descentWithAdjoint (B := C) (g := g × h) (J) (P) Q hb hi hC hc (hd) (XY) n
  let E₁ := quotientInvariantCochainEquiv H P₁ Q₁ hb₁ hi₁ hA hc₁ hd₁ X k.val.1
  let E₂ := quotientInvariantCochainEquiv L P₂ Q₂ hb₂ hi₂ hB hc₂ hd₂ Y k.val.2
  let R₁ := (pointRepresentation (cochainComodule q₁ X.coaction hA k.val.1)).invariants
  let R₂ := (pointRepresentation (cochainComodule q₂ Y.coaction hB k.val.2)).invariants
  let I := productInvariantCochainEquiv q₁ q₂ X.coaction Y.coaction q' hA hB hC
    (productQuotientAdjoint_atPoint H L P₁ P₂ Q₁ Q₂ Q hi₁ hi₂ hi hA hB hC) n
  have hpull (z : R₁ ⊗[ℂ] R₂) :
      mixedTensorCochainEquiv k.val.1 k.val.2
        (TensorProduct.map (Rel₁ k.val.1).subtype (Rel₂ k.val.2).subtype
          (TensorProduct.congr E₁ E₂ z)) x (exteriorPower.ιMulti ℂ k.val.2 y) =
      mixedTensorCochainEquiv k.val.1 k.val.2
        (TensorProduct.map R₁.subtype R₂.subtype z) (fun i ↦ H.toSubmodule.mkQ (x i))
        (exteriorPower.ιMulti ℂ k.val.2 (fun i ↦ L.toSubmodule.mkQ (y i))) := by
    exact mixedTensorCochain_pullback H.toSubmodule.mkQ L.toSubmodule.mkQ E₁ E₂
      (quotientInvariantCochainEquiv_apply H P₁ Q₁ hb₁ hi₁ hA hc₁ hd₁ X k.val.1)
      (quotientInvariantCochainEquiv_apply L P₂ Q₂ hb₂ hi₂ hB hc₂ hd₂ Y k.val.2)
      x y z
  let F' := invariantCochainTransport («C» := C) (V := X.V ⊗[ℂ] Y.V)
    e q (XY).coaction (productRationalTensor (A₁ := A) (A₂ := B) X.coaction Y.coaction)
    (productPairTensor_coaction P₁ P₂ hC X Y) hC n
  change mixedTensorCochainEquiv k.val.1 k.val.2
    (TensorProduct.map (Rel₁ k.val.1).subtype (Rel₂ k.val.2).subtype
      (TensorProduct.congr E₁ E₂ (I (F' (E.symm f)) k))) x (exteriorPower.ιMulti ℂ k.val.2 y) = _
  rw [hpull]
  unfold I
  rw [productInvariantCochainEquiv_val, productTensorCochainEquiv_apply_mixed]
  let u := Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘
    finCongr (Finset.mem_antidiagonal.mp k.property).symm
  have he (z : g × h) : e ((J).toSubmodule.mkQ z) =
      (H.toSubmodule.mkQ z.1, L.toSubmodule.mkQ z.2) :=
    productQuotientEquiv_mkQ H.toSubmodule L.toSubmodule z
  have hv : (fun i ↦ e ((J).toSubmodule.mkQ (u i))) =
      Fin.append (fun i ↦ (H.toSubmodule.mkQ (x i), 0))
        (fun j ↦ (0, L.toSubmodule.mkQ (y j))) ∘
          finCongr (Finset.mem_antidiagonal.mp k.property).symm := by
    have hblocks (i : Fin (k.val.1 + k.val.2)) :
        e ((J).toSubmodule.mkQ (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) i)) =
        Fin.append (fun i ↦ (H.toSubmodule.mkQ (x i), 0))
          (fun j ↦ (0, L.toSubmodule.mkQ (y j))) i := by
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp only [Fin.append_left]
        exact (he (x j, 0)).trans (congrArg (fun z ↦ (H.toSubmodule.mkQ (x j), z)) (map_zero L.toSubmodule.mkQ))
      · intro j
        simp only [Fin.append_right]
        exact (he (0, y j)).trans (congrArg (fun z ↦ (z, L.toSubmodule.mkQ (y j))) (map_zero H.toSubmodule.mkQ))
    exact funext fun i ↦ hblocks _
  unfold F'
  rw [invariantCochainTransport_apply]
  change (E.symm f).val (e.symm ∘ _) = f.val u
  rw [← hv]
  have hf := descentWithAdjoint_apply (B := C) (g := g × h) (J) (P) Q hb hi hC hc (hd) (XY) n (E.symm f) u
  change (E (E.symm f)).val u = _ at hf
  rw [E.apply_symm_apply] at hf
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using hf.symm

local notation "μ" => externalTensorRelativeCochain H L P₁ P₂ Q₁ Q₂ Q hb₁ hb₂ hb hi₁ hi₂ hi
  hA hB hC hc₁ hc₂ hc hd₁ hd₂ hd X Y

/-- The tensor product in a fixed bidegree corresponds to the relative
exterior product. -/
theorem productRelativeCochainEquiv_tmul (a b : ℕ) (f : Rel₁ a) (k : Rel₂ b) :
    let i : ProductCochainIndex (a+b) := ⟨(a,b), Finset.mem_antidiagonal.mpr rfl⟩
    productRelativeCochainEquiv H L P₁ P₂ Q₁ Q₂ Q hb₁ hb₂ hb hi₁ hi₂ hi
      hA hB hC hc₁ hc₂ hc hd₁ hd₂ hd X Y (a+b) (μ a b (f ⊗ₜ[ℂ] k)) =
      Pi.single (M := fun j : ProductCochainIndex (a+b) ↦ (Rel₁ j.val.1) ⊗[ℂ] (Rel₂ j.val.2)) i (f ⊗ₜ[ℂ] k) := by
  let i : ProductCochainIndex (a+b) := ⟨(a,b), Finset.mem_antidiagonal.mpr rfl⟩
  change _ = Pi.single (M := fun j : ProductCochainIndex (a+b) ↦ (Rel₁ j.val.1) ⊗[ℂ] (Rel₂ j.val.2)) i (f ⊗ₜ[ℂ] k)
  funext j
  apply (TensorProduct.map_injective_of_flat_flat (Rel₁ j.val.1).subtype (Rel₂ j.val.2).subtype
    Subtype.val_injective Subtype.val_injective)
  apply (mixedTensorCochainEquiv j.val.1 j.val.2).injective
  apply AlternatingMap.ext
  intro x
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro y
  change mixedTensorCochainEquiv j.val.1 j.val.2 _ x (exteriorPower.ιMulti ℂ j.val.2 y) =
    mixedTensorCochainEquiv j.val.1 j.val.2 _ x (exteriorPower.ιMulti ℂ j.val.2 y)
  rw [productRelativeCochainEquiv_apply_mixed, externalTensorRelativeCochain_tmul]
  by_cases hj : j = i
  · subst j
    simp only [Pi.single_eq_same, TensorProduct.map_tmul, Submodule.subtype_apply,
      mixedTensorCochainEquiv_tmul_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    have he : finCongr (Finset.mem_antidiagonal.mp i.property).symm = Equiv.refl (Fin (a+b)) :=
      Equiv.ext fun _ ↦ Fin.ext rfl
    rw [he]
    exact externalTensorCochain_apply_append a b f.val k.val x y
  · have hsum : j.val.1 + j.val.2 = a + b := Finset.mem_antidiagonal.mp j.property
    have hne : a ≠ j.val.1 := by
      intro he
      apply hj
      apply Subtype.ext
      exact Prod.ext he.symm (show j.val.2 = b by omega)
    rw [Pi.single_eq_of_ne hj, map_zero, map_zero, AlternatingMap.zero_apply, LinearMap.zero_apply]
    exact externalTensorCochain_apply_off_bidegree a b hsum.symm hne f.val k.val x y

variable (hs₁ : Function.Surjective Q₁.inclusion) (hs₂ : Function.Surjective Q₂.inclusion)
  (hs : Function.Surjective Q.inclusion)

local notation "d₁" => relativePairCochainDifferential H P₁ Q₁ hb₁ hi₁ hA hc₁ hd₁ X hs₁
local notation "d₂" => relativePairCochainDifferential L P₂ Q₂ hb₂ hi₂ hB hc₂ hd₂ Y hs₂
local notation "d" => dWithAdjoint (B := C) (g := g × h) (J) (P) Q hb hi hC hc (hd) (XY) hs
local notation "b₁" => (LieAlgebra.ad ℂ g).toLinearMap
local notation "b₂" => (LieAlgebra.ad ℂ h).toLinearMap
local notation "br" => (LieAlgebra.ad ℂ (g × h)).toLinearMap

/-- The relative Chevalley–Eilenberg differential on the product satisfies
the signed Leibniz identity on exterior products. -/
theorem externalTensorRelativeCochain_differential (a b : ℕ) (f : Rel₁ a) (k : Rel₂ b) :
    (d (a+b) (μ a b (f ⊗ₜ[ℂ] k))).val =
      (μ (a+1) b ((d₁ a f) ⊗ₜ[ℂ] k)).val.domDomCongr
          (finCongr (Nat.add_right_comm a 1 b)) +
        (-1 : ℂ)^a • (μ a (b+1) (f ⊗ₜ[ℂ] (d₂ b k))).val.domDomCongr
          (finCongr (Nat.add_assoc a b 1).symm) := by
  have hρ : productCochainCoefficientAction X.action.toLinearMap Y.action.toLinearMap =
      (XY).action.toLinearMap := by
    apply LinearMap.ext
    intro z
    apply TensorProduct.ext'
    intro x y
    exact (productPairTensor_action_tmul P₁ P₂ hC X Y z x y).symm
  have hbr : productCochainBracket (b₁) (b₂) = br := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    rw [productCochainBracket_apply]
    rfl
  have hCE := externalTensorCochain_differential X.action.toLinearMap Y.action.toLinearMap
    (b₁) (b₂) (fun x y ↦ (lie_skew y x).symm) (fun x y ↦ (lie_skew y x).symm) a b f.val k.val
  rw [hρ, hbr] at hCE
  change differential (XY).action.toLinearMap (br) (a+b) (μ a b (f ⊗ₜ[ℂ] k)).val = _
  simp only [externalTensorRelativeCochain_tmul]
  exact hCE

end ClassicalFPP.LieCochain
