import ClassicalFPP.ProductRelativeQuotient
import ClassicalFPP.RelativePairCochainDescent

/-! Exterior multiplication and its differential on relative cochains of algebraic pairs. -/

noncomputable section

open ClassicalFPP.RationalComodule WithConv
open scoped TensorProduct

namespace ClassicalFPP.LieCochain

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  [FiniteDimensional ℂ g] [FiniteDimensional ℂ h]
  (H : LieSubalgebra ℂ g) (L : LieSubalgebra ℂ h)
  (P₁ : PairCoordinates (ℂ ⊗[ℝ] A) g) (P₂ : PairCoordinates (ℂ ⊗[ℝ] B) h)
  (Q₁ : PairCoordinates (ℂ ⊗[ℝ] A) H) (Q₂ : PairCoordinates (ℂ ⊗[ℝ] B) L)

local notation "C₁" => ℂ ⊗[ℝ] A
local notation "C₂" => ℂ ⊗[ℝ] B
local notation "C" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "J" => productSubalgebra H L
local notation "P" => productPairCoordinates P₁ P₂

variable (Q : PairCoordinates C (J))
  (hb₁ : EnvelopingCoaction.PreservesBracket P₁.adjoint)
  (hb₂ : EnvelopingCoaction.PreservesBracket P₂.adjoint)
  (hb : EnvelopingCoaction.PreservesBracket (P).adjoint)
  (hi₁ : (H.incl.toLinearMap.rTensor C₁).comp Q₁.adjoint.coact =
    P₁.adjoint.coact.comp H.incl.toLinearMap)
  (hi₂ : (L.incl.toLinearMap.rTensor C₂).comp Q₂.adjoint.coact =
    P₂.adjoint.coact.comp L.incl.toLinearMap)
  (hi : ((J).incl.toLinearMap.rTensor C).comp Q.adjoint.coact =
    (P).adjoint.coact.comp (J).incl.toLinearMap)
  (hA : AlgebraicPointsSeparate C₁) (hB : AlgebraicPointsSeparate C₂)
  (hC : AlgebraicPointsSeparate C)
  (hc₁ : H.incl.comp Q₁.inclusion = P₁.inclusion)
  (hc₂ : L.incl.comp Q₂.inclusion = P₂.inclusion)
  (hc : (J).incl.comp Q.inclusion = (P).inclusion)
  (hd₁ : letI := P₁.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ C₁) (x : g),
      coactComponent (tangentFunctional C₁ D) x = ⁅P₁.inclusion D, x⁆)
  (hd₂ : letI := P₂.adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ C₂) (x : h),
      coactComponent (tangentFunctional C₂ D) x = ⁅P₂.inclusion D, x⁆)
  (hd : letI := (P).adjoint
    ∀ (D : AlgebraicGroupLieAlgebra ℂ C) (x : g × h),
      coactComponent (tangentFunctional C D) x = ⁅(P).inclusion D, x⁆)
  (X : GKModule.{u} P₁) (Y : GKModule.{u} P₂)

local notation "XY" => productPairTensor P₁ P₂ hC X Y
local notation "Rel₁" => relativePairCochains H P₁ Q₁ hb₁ hi₁ hA hc₁ hd₁ X
local notation "Rel₂" => relativePairCochains L P₂ Q₂ hb₂ hi₂ hB hc₂ hd₂ Y
local notation "Rel" => relativePairCochains (J) (P) Q hb hi hC hc hd (XY)

set_option backward.isDefEq.respectTransparency false in
private theorem externalTensorRelativeCochain_mem {a b : ℕ} (f : Rel₁ a) (k : Rel₂ b) :
    externalTensorCochain a b f.val k.val ∈ Rel (a + b) := by
  apply mem_relativePairCochains_of_horizontal_invariant (J) (P) Q hb hi hC hc hd (XY)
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
    rw [← he]
    have hv' : (H.toSubmodule.mkQ.prodMap L.toSubmodule.mkQ) (v i) = 0 :=
      Prod.ext ((Submodule.Quotient.mk_eq_zero H.toSubmodule).mpr hv.1)
        ((Submodule.Quotient.mk_eq_zero L.toSubmodule).mpr hv.2)
    change (externalTensorCochain a b (f.val.compLinearMap s) (k.val.compLinearMap t))
      ((H.toSubmodule.mkQ.prodMap L.toSubmodule.mkQ) ∘ v) = 0
    exact (externalTensorCochain a b (f.val.compLinearMap s) (k.val.compLinearMap t)).map_coord_zero i hv'
  · apply (cochainComodule_invariant_iff (P).adjoint (XY).coaction hC _ _).mpr
    intro p v
    let p₁ := p.ofConv.comp (productCoordinateInl A B).toAlgHom
    let p₂ := p.ofConv.comp (productCoordinateInr A B).toAlgHom
    have hdom : atPoint p.ofConv (P).adjoint =
        (atPoint p₁ P₁.adjoint).prodMap (atPoint p₂ P₂.adjoint) :=
      LinearMap.ext (product_adjoint_atPoint P₁ P₂ p.ofConv)
    have hcoef : atPoint p.ofConv (XY).coaction =
        TensorProduct.map (atPoint p₁ X.coaction) (atPoint p₂ Y.coaction) := by
      apply TensorProduct.ext'
      intro x y
      rw [TensorProduct.map_tmul]
      exact productPairTensor_atPoint P₁ P₂ hC X Y p.ofConv x y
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

set_option backward.isDefEq.respectTransparency false in
/-- The relative cochains of the product decompose into the tensor products of
relative cochains in complementary degrees. -/
def productRelativeCochainEquiv (n : ℕ) :
    Rel n ≃ₗ[ℂ] ((k : ProductCochainIndex n) → Rel₁ k.val.1 ⊗[ℂ] Rel₂ k.val.2) := by
  let e := productQuotientEquiv H.toSubmodule L.toSubmodule
  let q := quotientAdjointComodule (J) (P) Q hi hC
  let q' := transport q e.symm
  let F := AlternatingMap.domLCongr ℂ (XY).V (Fin n) ℂ e
  let R := pointRepresentation (cochainComodule q (XY).coaction hC n)
  let R' := pointRepresentation (cochainComodule q' (XY).coaction hC n)
  have htransport (p : C →ₐ[ℂ] ℂ) (z : (g ⧸ H.toSubmodule) × (h ⧸ L.toSubmodule)) :
      e.symm (atPoint p q' z) = atPoint p q (e.symm z) :=
    (atPoint_natural p e.symm.toLinearMap (transportHom q e.symm).map_coact z).symm
  have hF (p : WithConv (C →ₐ[ℂ] ℂ)) (f : Cochain ((g × h) ⧸ (J).toSubmodule) (XY).V n) :
      R' p (F f) = F (R p f) := by
    change atPoint p.ofConv (cochainComodule q' (XY).coaction hC n) (F f) =
      F (atPoint p.ofConv (cochainComodule q (XY).coaction hC n) f)
    rw [cochainComodule_atPoint, cochainComodule_atPoint]
    apply AlternatingMap.ext
    intro v
    change atPoint p.ofConv (XY).coaction (f (fun i ↦ e.symm (atPoint (p⁻¹).ofConv q' (v i)))) =
      atPoint p.ofConv (XY).coaction (f (fun i ↦ atPoint (p⁻¹).ofConv q (e.symm (v i))))
    simp only [htransport]
  have hmem (f : Cochain ((g × h) ⧸ (J).toSubmodule) (XY).V n) :
      f ∈ R.invariants ↔ F f ∈ R'.invariants := by
    constructor
    · intro hf p
      rw [hF, hf p]
    · intro hf p
      apply F.injective
      rw [← hF]
      exact hf p
  let F' := F.ofSubmodules R.invariants R'.invariants (by
    ext v
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (hmem f).mp hf
    · intro hv
      obtain ⟨f, rfl⟩ := F.surjective v
      exact ⟨f, (hmem f).mpr hv, rfl⟩)
  let E := quotientInvariantCochainEquiv (J) (P) Q hb hi hC hc hd (XY) n
  let E₁ := quotientInvariantCochainEquiv H P₁ Q₁ hb₁ hi₁ hA hc₁ hd₁ X
  let E₂ := quotientInvariantCochainEquiv L P₂ Q₂ hb₂ hi₂ hB hc₂ hd₂ Y
  let I := productInvariantCochainEquiv
    (quotientAdjointComodule H P₁ Q₁ hi₁ hA) (quotientAdjointComodule L P₂ Q₂ hi₂ hB)
    X.coaction Y.coaction q' hA hB hC
    (productQuotientAdjoint_atPoint H L P₁ P₂ Q₁ Q₂ Q hi₁ hi₂ hi hA hB hC) n
  exact E.symm.trans (F'.trans (I.trans (LinearEquiv.piCongrRight fun k ↦
    TensorProduct.congr (E₁ k.val.1) (E₂ k.val.2))))

set_option backward.isDefEq.respectTransparency false in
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
      finCongr (Finset.Nat.mem_antidiagonal.mp k.property).symm) := by
  let e := productQuotientEquiv H.toSubmodule L.toSubmodule
  let q := quotientAdjointComodule (J) (P) Q hi hC
  let q' := transport q e.symm
  let q₁ := quotientAdjointComodule H P₁ Q₁ hi₁ hA
  let q₂ := quotientAdjointComodule L P₂ Q₂ hi₂ hB
  let E := quotientInvariantCochainEquiv (J) (P) Q hb hi hC hc hd (XY) n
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
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, AlternatingMap.add_apply, LinearMap.add_apply, hz, hw]
    | tmul a b =>
      rw [TensorProduct.congr_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        mixedTensorCochainEquiv_tmul_apply, mixedTensorCochainEquiv_tmul_apply]
      simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Submodule.subtype_apply]
      rw [quotientInvariantCochainEquiv_apply, quotientInvariantCochainEquiv_apply]
  change mixedTensorCochainEquiv k.val.1 k.val.2
    (TensorProduct.map (Rel₁ k.val.1).subtype (Rel₂ k.val.2).subtype
      (TensorProduct.congr E₁ E₂ (I _ k))) x (exteriorPower.ιMulti ℂ k.val.2 y) = _
  rw [hpull]
  unfold I
  rw [productInvariantCochainEquiv_val, productTensorCochainEquiv_apply_mixed]
  let u := Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) ∘
    finCongr (Finset.Nat.mem_antidiagonal.mp k.property).symm
  have he (z : g × h) : e ((J).toSubmodule.mkQ z) =
      (H.toSubmodule.mkQ z.1, L.toSubmodule.mkQ z.2) :=
    productQuotientEquiv_mkQ H.toSubmodule L.toSubmodule z
  have hv : (fun i ↦ e ((J).toSubmodule.mkQ (u i))) =
      Fin.append (fun i ↦ (H.toSubmodule.mkQ (x i), 0))
        (fun j ↦ (0, L.toSubmodule.mkQ (y j))) ∘
          finCongr (Finset.Nat.mem_antidiagonal.mp k.property).symm := by
    have hblocks (i : Fin (k.val.1 + k.val.2)) :
        e ((J).toSubmodule.mkQ (Fin.append (fun i ↦ (x i, 0)) (fun j ↦ (0, y j)) i)) =
        Fin.append (fun i ↦ (H.toSubmodule.mkQ (x i), 0))
          (fun j ↦ (0, L.toSubmodule.mkQ (y j))) i := by
      refine Fin.addCases ?_ ?_ i
      · intro j
        simp [he]
      · intro j
        simp [he]
    exact funext fun i ↦ hblocks _
  change (E.symm f).val (e.symm ∘ _) = f.val u
  rw [← hv]
  have hf := quotientInvariantCochainEquiv_apply (J) (P) Q hb hi hC hc hd (XY) n (E.symm f) u
  change (E (E.symm f)).val u = _ at hf
  rw [E.apply_symm_apply] at hf
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using hf.symm

local notation "μ" => externalTensorRelativeCochain H L P₁ P₂ Q₁ Q₂ Q hb₁ hb₂ hb hi₁ hi₂ hi
  hA hB hC hc₁ hc₂ hc hd₁ hd₂ hd X Y

/-- The tensor product in a fixed bidegree corresponds to the relative
exterior product. -/
theorem productRelativeCochainEquiv_tmul (a b : ℕ) (f : Rel₁ a) (k : Rel₂ b) :
    let i : ProductCochainIndex (a+b) := ⟨(a,b), Finset.Nat.mem_antidiagonal.mpr rfl⟩
    productRelativeCochainEquiv H L P₁ P₂ Q₁ Q₂ Q hb₁ hb₂ hb hi₁ hi₂ hi
      hA hB hC hc₁ hc₂ hc hd₁ hd₂ hd X Y (a+b) (μ a b (f ⊗ₜ[ℂ] k)) =
      Pi.single i (f ⊗ₜ[ℂ] k) := by
  let i : ProductCochainIndex (a+b) := ⟨(a,b), Finset.Nat.mem_antidiagonal.mpr rfl⟩
  change _ = Pi.single i (f ⊗ₜ[ℂ] k)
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
    have he : finCongr (Finset.Nat.mem_antidiagonal.mp i.property).symm = Equiv.refl (Fin (a+b)) :=
      Equiv.ext fun _ ↦ Fin.ext rfl
    rw [he]
    exact externalTensorCochain_apply_append a b f.val k.val x y
  · have hsum : j.val.1 + j.val.2 = a + b := Finset.Nat.mem_antidiagonal.mp j.property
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
local notation "d" => relativePairCochainDifferential (J) (P) Q hb hi hC hc hd (XY) hs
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
