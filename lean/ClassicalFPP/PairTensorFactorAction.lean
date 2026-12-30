import ClassicalFPP.PairRationalTensor
import ClassicalFPP.TensorFactorWeights
import Mathlib.Data.List.OfFn

/-! Pointwise actions in finite tensor products of rational joint modules. -/

noncomputable section

open ClassicalFPP.RationalComodule
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace ClassicalFPP

universe u

variable {B g : Type u} [CommRing B] [HopfAlgebra ℂ B]
  [LieRing g] [LieAlgebra ℂ g] {P : GKCoordinates B g} [R : P.Presentation]

attribute [simp] Representations.rationalTensorProduct_coaction

/-- The action on the tensor product linearizes the two factor actions. -/
theorem pairTensor_atPoint (p : B →ₐ[ℂ] ℂ) (X Y : Representations.{u} P) :
    atPoint p (X.rationalTensorProduct Y).coaction =
      TensorProduct.map (atPoint p X.coaction) (atPoint p Y.coaction) := by
  rw [Representations.rationalTensorProduct_coaction]
  apply TensorProduct.ext'
  intro x y
  exact atPoint_tensor p X.coaction Y.coaction x y

theorem pairTensor_atPoint_tmul (p : B →ₐ[ℂ] ℂ) (X Y : Representations.{u} P)
    (x : X.V) (y : Y.V) :
    atPoint p (X.rationalTensorProduct Y).coaction (x ⊗ₜ[ℂ] y) =
      atPoint p X.coaction x ⊗ₜ[ℂ] atPoint p Y.coaction y :=
  LinearMap.congr_fun (pairTensor_atPoint p X Y) (x ⊗ₜ[ℂ] y)

/-- When a point acts by a scalar on each factor, it acts by the
product of the scalars on the tensor product. -/
theorem pairTensorFold_atPoint_eq_smul (p : B →ₐ[ℂ] ℂ) {r : ℕ}
    (X : Fin r → Representations.{u} P) (Y : Representations.{u} P) (a : Fin r → ℂ) (b : ℂ)
    (hX : ∀ l, atPoint p (X l).coaction = a l • LinearMap.id)
    (hY : atPoint p Y.coaction = b • LinearMap.id) :
    atPoint p ((List.ofFn X).foldr Representations.rationalTensorProduct Y).coaction =
      ((∏ l, a l) * b) • LinearMap.id := by
  induction r with
  | zero =>
    rw [List.ofFn_zero (f := X), Fintype.prod_empty, one_mul]
    exact hY
  | succ r ih =>
    rw [List.ofFn_succ]
    change atPoint p ((X 0).rationalTensorProduct
      ((List.ofFn (X ∘ Fin.succ)).foldr Representations.rationalTensorProduct Y)).coaction = _
    rw [pairTensor_atPoint, hX 0, ih (X ∘ Fin.succ) (a ∘ Fin.succ) (fun l ↦ hX l.succ),
      Fin.prod_univ_succ]
    apply TensorProduct.ext'
    intro u v
    simp only [TensorProduct.map_tmul, LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.smul_tmul_smul,
      Function.comp_apply, mul_assoc]
    rfl

/-- A point acting trivially on each tensor factor acts trivially on the
full tensor product. -/
theorem pairTensorFold_atPoint_eq_id (p : B →ₐ[ℂ] ℂ) (xs : List (Representations.{u} P)) (Y : Representations.{u} P)
    (h : ∀ X ∈ xs, atPoint p X.coaction = LinearMap.id)
    (hY : atPoint p Y.coaction = LinearMap.id) :
    atPoint p (xs.foldr Representations.rationalTensorProduct Y).coaction = LinearMap.id := by
  induction xs with
  | nil => exact hY
  | cons X xs ih =>
    change atPoint p (X.rationalTensorProduct (xs.foldr Representations.rationalTensorProduct Y)).coaction = _
    rw [pairTensor_atPoint, h X (by simp), ih (fun Z hZ ↦ h Z (List.mem_cons_of_mem X hZ)),
      TensorProduct.map_id]
    rfl

/-- Removing factors on which all prescribed points act trivially
preserves the existence of a nonzero simultaneous eigenvector. -/
theorem pairTensorFold_eigenvector_tail {I : Type*} (p : I → B →ₐ[ℂ] ℂ)
    (a : I → ℂ) (xs : List (Representations.{u} P)) (Y : Representations.{u} P)
    (h : ∀ i, ∀ X ∈ xs, atPoint (p i) X.coaction = LinearMap.id)
    (v : (xs.foldr Representations.rationalTensorProduct Y).V) (hv : v ≠ 0)
    (he : ∀ i, atPoint (p i) (xs.foldr Representations.rationalTensorProduct Y).coaction v = a i • v) :
    ∃ y : Y.V, y ≠ 0 ∧ ∀ i, atPoint (p i) Y.coaction y = a i • y := by
  induction xs with
  | nil => exact ⟨v, hv, he⟩
  | cons X xs ih =>
    let Z := xs.foldr Representations.rationalTensorProduct Y
    change (v : X.V ⊗[ℂ] Z.V) ≠ 0 at hv
    obtain ⟨u, hu, hue⟩ := tensorFactor_eigenvector_right (Module.Free.chooseBasis ℂ X.V)
      (fun i ↦ atPoint (p i) Z.coaction) a v hv (fun i ↦ by
        have h' := he i
        change atPoint (p i) (X.rationalTensorProduct Z).coaction v = _ at h'
        rw [pairTensor_atPoint, h i X (by simp)] at h'
        exact h')
    exact ih (fun i X hX ↦ h i X (List.mem_cons_of_mem _ hX)) u hu hue

/-- A simultaneous eigenvector in a finite tensor product determines a
nonzero eigenvector in any single factor on which the points can act nontrivially. -/
theorem pairTensorFold_eigenvector_factor {I : Type*} (p : I → B →ₐ[ℂ] ℂ) (a : I → ℂ)
    (xs ys : List (Representations.{u} P)) (X Y : Representations.{u} P)
    (hxs : ∀ i, ∀ Z ∈ xs, atPoint (p i) Z.coaction = LinearMap.id)
    (hys : ∀ i, ∀ Z ∈ ys, atPoint (p i) Z.coaction = LinearMap.id)
    (hY : ∀ i, atPoint (p i) Y.coaction = LinearMap.id)
    (v : (xs.foldr Representations.rationalTensorProduct
      (X.rationalTensorProduct (ys.foldr Representations.rationalTensorProduct Y))).V) (hv : v ≠ 0)
    (he : ∀ i, atPoint (p i) (xs.foldr Representations.rationalTensorProduct
      (X.rationalTensorProduct (ys.foldr Representations.rationalTensorProduct Y))).coaction v = a i • v) :
    ∃ x : X.V, x ≠ 0 ∧ ∀ i, atPoint (p i) X.coaction x = a i • x := by
  let Z := ys.foldr Representations.rationalTensorProduct Y
  obtain ⟨w, hw, hwe⟩ := pairTensorFold_eigenvector_tail p a xs
    (X.rationalTensorProduct Z) hxs v hv he
  apply tensorFactor_eigenvector_left (Module.Free.chooseBasis ℂ Z.V)
    (fun i ↦ atPoint (p i) X.coaction) a w hw
  intro i
  have hi := hwe i
  rw [pairTensor_atPoint, pairTensorFold_atPoint_eq_id (p i) ys Y (hys i) (hY i)] at hi
  exact hi

/-- Character detection in the factor at a specified index of the
ordered tensor product. -/
theorem pairTensorFold_eigenvector_get {I : Type*} (p : I → B →ₐ[ℂ] ℂ) (a : I → ℂ)
    (xs : List (Representations.{u} P)) (Y : Representations.{u} P) (j : Fin xs.length)
    (h : ∀ i (l : Fin xs.length), l ≠ j → atPoint (p i) (xs.get l).coaction = LinearMap.id)
    (hY : ∀ i, atPoint (p i) Y.coaction = LinearMap.id)
    (v : (xs.foldr Representations.rationalTensorProduct Y).V) (hv : v ≠ 0)
    (he : ∀ i, atPoint (p i) (xs.foldr Representations.rationalTensorProduct Y).coaction v = a i • v) :
    ∃ y : (xs.get j).V, y ≠ 0 ∧ ∀ i, atPoint (p i) (xs.get j).coaction y = a i • y := by
  induction xs with
  | nil => exact j.elim0
  | cons X xs ih =>
    refine Fin.cases (motive := fun j ↦
      (∀ i (l : Fin (X :: xs).length), l ≠ j → atPoint (p i) ((X :: xs).get l).coaction = LinearMap.id) →
        ∃ y : ((X :: xs).get j).V, y ≠ 0 ∧ ∀ i,
          atPoint (p i) ((X :: xs).get j).coaction y = a i • y) ?_ (fun j ↦ ?_) j h
    · intro h0
      apply pairTensorFold_eigenvector_factor p a [] xs X Y (by simp) _ hY v hv he
      intro i Z hZ
      obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hZ
      exact h0 i l.succ (Fin.succ_ne_zero l)
    · intro hs
      let Z := xs.foldr Representations.rationalTensorProduct Y
      have hX (i : I) : atPoint (p i) X.coaction = LinearMap.id := hs i 0 (Ne.symm (Fin.succ_ne_zero j))
      obtain ⟨w, hw, hwe⟩ := tensorFactor_eigenvector_right (Module.Free.chooseBasis ℂ X.V)
        (fun i ↦ atPoint (p i) Z.coaction) a v hv (fun i ↦ by
          have he' := he i
          change atPoint (p i) (X.rationalTensorProduct Z).coaction v = _ at he'
          rw [pairTensor_atPoint, hX] at he'
          exact he')
      exact ih j (fun i l hl ↦ hs i l.succ fun hEq ↦ hl (Fin.succ_injective _ hEq)) w hw hwe

/-- Character detection for a tensor product indexed by a finite ordinal. -/
theorem pairTensorFold_eigenvector_ofFn {I : Type*} (p : I → B →ₐ[ℂ] ℂ) (a : I → ℂ)
    {r : ℕ} (X : Fin r → Representations.{u} P) (Y : Representations.{u} P) (j : Fin r)
    (h : ∀ i l, l ≠ j → atPoint (p i) (X l).coaction = LinearMap.id)
    (hY : ∀ i, atPoint (p i) Y.coaction = LinearMap.id)
    (v : ((List.ofFn X).foldr Representations.rationalTensorProduct Y).V) (hv : v ≠ 0)
    (he : ∀ i, atPoint (p i) ((List.ofFn X).foldr Representations.rationalTensorProduct Y).coaction v = a i • v) :
    ∃ y : (X j).V, y ≠ 0 ∧ ∀ i, atPoint (p i) (X j).coaction y = a i • y := by
  let j' := Fin.cast (List.length_ofFn (f := X)).symm j
  have hh : ∀ i (l : Fin (List.ofFn X).length), l ≠ j' →
      atPoint (p i) ((List.ofFn X).get l).coaction = LinearMap.id := by
    intro i l hl
    rw [List.get_ofFn]
    apply h i
    intro heq
    apply hl
    apply Fin.ext
    exact congrArg (fun l : Fin r ↦ l.val) heq
  have hresult := pairTensorFold_eigenvector_get p a (List.ofFn X) Y j' hh hY v hv he
  have hj : (List.ofFn X).get j' = X j := by
    rw [List.get_ofFn]
    congr 1
  rw [hj] at hresult
  exact hresult

private theorem fixedLeftTensor_injective {X Y : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (v : X) (hv : v ≠ 0) :
    Function.Injective (TensorProduct.mk ℂ X Y v) := by
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let P := (TensorProduct.lid ℂ Y).toLinearMap.comp (ℓ.rTensor Y)
  have h : Function.LeftInverse P (TensorProduct.mk ℂ X Y v) := by
    intro y
    change TensorProduct.lid ℂ Y (ℓ.rTensor Y (v ⊗ₜ[ℂ] y)) = y
    rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hℓ, one_smul]
  exact h.injective

/-- If the probes for each factor single out its prescribed line and
act trivially on every other factor, the joint eigenvectors are precisely
tensors of the prescribed vectors with vectors of the last factor. -/
theorem pairTensorFold_prescribedLines {r : ℕ} (X : Fin r → Representations.{u} P)
    (Y : Representations.{u} P) (v : ∀ i, (X i).V) (hv : ∀ i, v i ≠ 0)
    (T : Fin r → Type) (p : ∀ i, T i → B →ₐ[ℂ] ℂ) (a : ∀ i, T i → ℂ)
    (hX : ∀ i (z : T i) l, l ≠ i → atPoint (p i z) (X l).coaction = LinearMap.id)
    (hY : ∀ i (z : T i), atPoint (p i z) Y.coaction = LinearMap.id)
    (hline : ∀ i {W : Type u} [AddCommGroup W] [Module ℂ W] (x : (X i).V ⊗[ℂ] W),
      (∀ z : T i, TensorProduct.map (atPoint (p i z) (X i).coaction) LinearMap.id x = a i z • x) →
      ∃ y : W, x = v i ⊗ₜ[ℂ] y) :
    ∃ f : Y.V →ₗ[ℂ] ((List.ofFn X).foldr Representations.rationalTensorProduct Y).V,
      Function.Injective f ∧
      (∀ (q : B →ₐ[ℂ] ℂ) (c : Fin r → ℂ),
        (∀ i, atPoint q (X i).coaction (v i) = c i • v i) → ∀ y,
        atPoint q ((List.ofFn X).foldr Representations.rationalTensorProduct Y).coaction (f y) =
          (∏ i, c i) • f (atPoint q Y.coaction y)) ∧
      ∀ x : ((List.ofFn X).foldr Representations.rationalTensorProduct Y).V,
        (∀ i (z : T i), atPoint (p i z) ((List.ofFn X).foldr Representations.rationalTensorProduct Y).coaction x =
          a i z • x) → ∃ y, x = f y := by
  induction r with
  | zero =>
    rw [List.ofFn_zero (f := X)]
    refine ⟨LinearMap.id, Function.injective_id, ?_, fun x _ ↦ ⟨x, rfl⟩⟩
    intro q c _ y
    rw [Fintype.prod_empty, one_smul]
    rfl
  | succ r ih =>
    rw [List.ofFn_succ]
    let Z := (List.ofFn (X ∘ Fin.succ)).foldr Representations.rationalTensorProduct Y
    obtain ⟨f, hf, heval, hsupp⟩ := ih (X ∘ Fin.succ) (fun i ↦ v i.succ)
      (fun i ↦ hv i.succ) (T ∘ Fin.succ) (fun i ↦ p i.succ) (fun i ↦ a i.succ)
      (fun i z l hl ↦ hX i.succ z l.succ (fun h ↦ hl (Fin.succ_injective _ h)))
      (fun i ↦ hY i.succ) (fun i ↦ hline i.succ)
    let L := TensorProduct.mk ℂ (X 0).V Z.V (v 0)
    have hL := fixedLeftTensor_injective (Y := Z.V) (v 0) (hv 0)
    refine ⟨L.comp f, hL.comp hf, ?_, ?_⟩
    · intro q c hc y
      change atPoint q ((X 0).rationalTensorProduct Z).coaction (v 0 ⊗ₜ[ℂ] f y) =
        (∏ i, c i) • (v 0 ⊗ₜ[ℂ] f (atPoint q Y.coaction y))
      have hZ : atPoint q Z.coaction (f y) = (∏ i : Fin r, c i.succ) • f (atPoint q Y.coaction y) :=
        heval q (c ∘ Fin.succ) (fun i ↦ hc i.succ) y
      rw [pairTensor_atPoint_tmul, hc 0, hZ,
        TensorProduct.smul_tmul_smul, Fin.prod_univ_succ]
    · intro x hx
      have hhead (z : T 0) : atPoint (p 0 z) Z.coaction = LinearMap.id := by
        apply pairTensorFold_atPoint_eq_id _ _ Y _ (hY 0 z)
        intro U hU
        obtain ⟨i, hi⟩ := List.mem_ofFn.mp hU
        rw [← hi]
        exact hX 0 z i.succ (Fin.succ_ne_zero i)
      obtain ⟨w, hw⟩ := hline 0 (W := Z.V) x (fun z ↦ by
        have hh := hx 0 z
        change atPoint (p 0 z) ((X 0).rationalTensorProduct Z).coaction x = _ at hh
        rw [pairTensor_atPoint, hhead z] at hh
        exact hh)
      have htail (i : Fin r) (z : (T ∘ Fin.succ) i) :
          atPoint (p i.succ z) Z.coaction w = a i.succ z • w := by
        apply hL
        rw [map_smul]
        change (v 0 ⊗ₜ[ℂ] atPoint (p i.succ z) Z.coaction w) =
          a i.succ z • (v 0 ⊗ₜ[ℂ] w)
        have hh := hx i.succ z
        change atPoint (p i.succ z) ((X 0).rationalTensorProduct Z).coaction x = _ at hh
        rw [hw,pairTensor_atPoint_tmul,
          hX i.succ z 0 (Ne.symm (Fin.succ_ne_zero i)), LinearMap.id_apply] at hh
        exact hh
      obtain ⟨y, hy⟩ := hsupp w htail
      exact ⟨y, hw.trans (congrArg L hy)⟩

end ClassicalFPP
