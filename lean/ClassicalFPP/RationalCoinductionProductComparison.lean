import ClassicalFPP.CanonicalProductPairTensorEnveloping
import ClassicalFPP.RationalCoinductionPartialEvaluation
import ClassicalFPP.RationalCoinductionProductParabolic
import ClassicalFPP.RationalCoinductionProductCoordinates
import ClassicalFPP.LieRestrictionCoinduction

/-! Comparison of the tensor of the factor counits with the joint evaluation. -/

noncomputable section

open CategoryTheory LieAlgebra ClassicalFPP.RationalComodule TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 850000
set_option Elab.async false

namespace ClassicalFPP.RationalCoinduction

universe u

variable {A B g h : Type u} [CommRing A] [HopfAlgebra ℝ A] [CommRing B] [HopfAlgebra ℝ B]
  [LieRing g] [LieAlgebra ℂ g] [LieRing h] [LieAlgebra ℂ h]
  (p : LieSubalgebra ℂ g) (q : LieSubalgebra ℂ h)
  {P : GKCoordinates (ℂ ⊗[ℝ] A) g} [P.Presentation] {Q : GKCoordinates (ℂ ⊗[ℝ] B) h} [Q.Presentation]
  {Pp : GKCoordinates (ℂ ⊗[ℝ] A) p} [Pp.Presentation] {Qq : GKCoordinates (ℂ ⊗[ℝ] B) q} [Qq.Presentation]
  (Z : Representations.{u} Pp) (W : Representations.{u} Qq)
  (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
  (hQ : EnvelopingCoaction.PreservesBracket Q.adjoint)
  (hC : AlgebraicPointsSeparate (ℂ ⊗[ℝ] (A ⊗[ℝ] B)))
  (hR : EnvelopingCoaction.PreservesBracket (productPairCoordinates P Q).adjoint)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ρ" => UniversalEnvelopingAlgebra.lift ℂ
local notation "Umap" => TauCeti.UniversalEnvelopingAlgebra.map ℂ
private abbrev productComparisonCoinduced {D k : Type u} [CommRing D] [HopfAlgebra ℂ D]
    [LieRing k] [LieAlgebra ℂ k] (s : LieSubalgebra ℂ k)
    {L : GKCoordinates D k} [L.Presentation] {M : GKCoordinates D s} [M.Presentation]
    (A : Representations.{u} M) (hL : EnvelopingCoaction.PreservesBracket L.adjoint) :
    Representations.{u} L := coinduced.{u,u,u} s A hL

local notation "X" => productComparisonCoinduced (D := ℂ ⊗[ℝ] A) (L := P) p Z hP
local notation "Y" => productComparisonCoinduced (D := ℂ ⊗[ℝ] B) (L := Q) q W hQ
local notation "T" =>
  productPairTensor (A := A) (B := B) (g := g) (h := h) P Q hC (X) (Y)
local notation "eT" =>
  productPairTensorLinearEquiv (A := A) (B := B) (g := g) (h := h) P Q hC (X) (Y)
local notation "pq" => LieHom.range (p.incl.prodMap q.incl)
local notation "ZW" =>
  productParabolicCoefficient (A := A) (B := B) (g := g) (h := h) p q Pp Qq hC Z W
local notation "Cp" => ℂ ⊗[ℝ] (A ⊗[ℝ] B)
local notation "Pprod" =>
  productPairCoordinates (A₁ := A) (A₂ := B) (g := g) (h := h) P Q
local notation "R" =>
  productComparisonCoinduced (D := Cp) (k := g × h) (L := (Pprod))
    (M := productParabolicPair (A := A) (B := B) (g := g) (h := h) p q Pp Qq) (pq) (ZW) hR

private def productEnvelopingEvaluation (v : (R).V) (a : U (g × h)) :
    Z.V ⊗[ℂ] W.V :=
  (toEnveloping (pq) (B := Cp) (P := (Pprod)) (ZW) hR v) a

local notation "Ev" =>
  productEnvelopingEvaluation (A := A) (B := B) p q (P := P) (Q := Q)
    (Pp := Pp) (Qq := Qq) Z W hC hR

/-- The two counit identities, before specializing to a product parabolic. -/
private theorem exists_coinduction_counit {D l : Type u} [CommRing D] [HopfAlgebra ℂ D]
    [LieRing l] [LieAlgebra ℂ l] (r : LieSubalgebra ℂ l)
    {L : GKCoordinates D l} [L.Presentation] {M : GKCoordinates D r} [M.Presentation]
    (V : Representations.{u} M) (hL : EnvelopingCoaction.PreservesBracket L.adjoint) :
    let S : Representations.{u} L := productComparisonCoinduced (L := L) r V hL
    ∃ e : S.V →ₗ[ℂ] V.V,
      Representations.IntertwinesRestriction r.incl LinearMap.id S V e ∧
      ∀ (a : U l) (v : S.V), e (ρ S.action a v) = toEnveloping r (P := L) V hL v a :=
  ⟨inducingEvaluation r (P := L) V hL, inducingEvaluation_intertwines r (P := L) V hL,
    inducingEvaluation_enveloping_action r (P := L) V hL⟩

private theorem exists_productCoinduction_lift :
    let S₀ : Representations.{u} (Pprod) := (T)
    let S₁ : Representations.{u} (Pprod) := (R)
    let ev : S₁.V → U (g × h) → Z.V ⊗[ℂ] W.V := (Ev)
    ∃ F : S₀.V →ₗ[ℂ] S₁.V, S₀.Intertwines S₁ F ∧
      ∀ (a : U (g × h)) (v : S₀.V), ev (F.toFun v) a =
        TensorProduct.map (inducingEvaluation p (P := P) Z hP)
          (inducingEvaluation q (P := Q) W hQ) (ρ S₀.action a v) := by
  intro S₀ S₁ ev
  let e := inducingEvaluation p (P := P) Z hP
  let d := inducingEvaluation q (P := Q) W hQ
  have he := inducingEvaluation_intertwines p (P := P) Z hP
  have hd := inducingEvaluation_intertwines q (P := Q) W hQ
  exact exists_lift_with_enveloping_evaluation (pq) (B := Cp) (P := (Pprod)) (ZW) hR
    (T) (TensorProduct.map e d)
    (productParabolic_map_intertwines (A := A) (B := B) p q Pp Qq hC Z W (X) (Y) e d he hd)

/-- The canonical intertwining map to product rational coinduction,
specified on every product enveloping element. -/
theorem exists_productCoinduction_map :
    let S₀ : Representations.{u} (Pprod) := (T)
    let S₁ : Representations.{u} (Pprod) := (R)
    let ev : S₁.V → U (g × h) → Z.V ⊗[ℂ] W.V := (Ev)
    let tmul : (X).V ⊗[ℂ] (Y).V ≃ₗ[ℂ] S₀.V := (eT)

    ∃ F : S₀.V →ₗ[ℂ] S₁.V, S₀.Intertwines S₁ F ∧
      ∀ (a : U g) (b : U h) (v : (X).V) (w : (Y).V),
        ev (F.toFun (tmul.toFun (v ⊗ₜ[ℂ] w)))
          (Umap (LieHom.inr ℂ g h) b * Umap (LieHom.inl ℂ g h) a) =
        toEnveloping p (P := P) Z hP v a ⊗ₜ[ℂ] toEnveloping q (P := Q) W hQ w b := by
  intro S₀ S₁ ev tmul
  let e := inducingEvaluation p (P := P) Z hP
  let d := inducingEvaluation q (P := Q) W hQ
  obtain ⟨F, hF, hEval⟩ := exists_productCoinduction_lift (A := A) (B := B) p q
    (P := P) (Q := Q) Z W hP hQ hC hR
  refine ⟨F, hF, fun a b v w ↦ ?_⟩
  let a₀ := Umap (LieHom.inr ℂ g h) b * Umap (LieHom.inl ℂ g h) a
  calc
    _ = TensorProduct.map e d (ρ (T).action a₀ ((eT) (v ⊗ₜ[ℂ] w))) := hEval a₀ ((eT) (v ⊗ₜ[ℂ] w))
    _ = TensorProduct.map e d (ρ (X).action a v ⊗ₜ[ℂ] ρ (Y).action b w) :=
      congrArg (TensorProduct.map e d) (productPairTensor_enveloping_product (A := A) (B := B) (P := P) (Q := Q) hC (X) (Y) a b v w)
    _ = e (ρ (X).action a v) ⊗ₜ[ℂ] d (ρ (Y).action b w) := TensorProduct.map_tmul _ _ _ _
    _ = _ := congrArg₂ (fun x y ↦ x ⊗ₜ[ℂ] y)
      (inducingEvaluation_enveloping_action p (P := P) Z hP a v)
      (inducingEvaluation_enveloping_action q (P := Q) W hQ b w)


variable {I J : Type u}

/-- A map which realizes the tensor product of two separating coordinate maps
is bijective if every joint coordinate vector belongs to that tensor product. -/
private theorem bijective_of_joint_coordinates
    {L M N O V V' : Type u}
    [AddCommGroup L] [Module ℂ L] [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup O] [Module ℂ O]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (t : L ⊗[ℂ] M ≃ₗ[ℂ] V) (F : V →ₗ[ℂ] V')
    (f : L →ₗ[ℂ] (I →₀ N)) (k : M →ₗ[ℂ] (J →₀ O))
    (E : V' →ₗ[ℂ] (I × J →₀ N ⊗[ℂ] O))
    (hf : Function.Injective f) (hk : Function.Injective k) (hE : Function.Injective E)
    (hc : ∀ x y i j, E (F (t (x ⊗ₜ[ℂ] y))) (i, j) = f x i ⊗ₜ[ℂ] k y j)
    (hs : ∀ v, ∃ z, finsuppTensorFinsupp ℂ ℂ N O I J (TensorProduct.map f k z) = E v) :
    Function.Bijective F := by
  let D := finsuppTensorFinsupp ℂ ℂ N O I J
  have hm (z : L ⊗[ℂ] M) : E (F (t z)) = D (TensorProduct.map f k z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      rw [TensorProduct.map_tmul]
      apply Finsupp.ext
      rintro ⟨i, j⟩
      exact (hc x y i j).trans (finsuppTensorFinsupp_apply ℂ ℂ N O I J (f x) (k y) i j).symm
  constructor
  · intro x y hxy
    obtain ⟨z, rfl⟩ := t.surjective x
    obtain ⟨w, rfl⟩ := t.surjective y
    apply congrArg t
    apply TensorProduct.map_injective_of_flat_flat f k hf hk
    exact D.injective ((hm z).symm.trans ((congrArg E hxy).trans (hm w)))
  · intro y
    obtain ⟨z, hz⟩ := hs y
    exact ⟨t z, hE ((hm z).trans hz)⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- For any module over the product pair, a parabolic intertwiner gives
the four equivariance identities required for partial evaluation. -/
private theorem product_coordinates_mem_range
    (S : Representations.{u} (Pprod)) (e : S.V →ₗ[ℂ] Z.V ⊗[ℂ] W.V)
    (he : Representations.IntertwinesRestriction (pq).incl LinearMap.id S (ZW) e)
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (m : I → U g) (n : J → U h)
    (f : (X).V →ₗ[ℂ] (I →₀ Z.V))
    (k : (Y).V →ₗ[ℂ] (J →₀ W.V))
    (hf : Function.Injective f) (hk : Function.Injective k)
    (hf' : ∀ x i, f x i = toEnveloping p (P := P) Z hP x (m i))
    (hk' : ∀ y j, k y j = toEnveloping q (P := Q) W hQ y (n j))
    (v : S.V) (y : I × J →₀ Z.V ⊗[ℂ] W.V)
    (hy : ∀ i j, y (i, j) = e (ρ S.action
      (Umap (LieHom.inr ℂ g h) (n j) * Umap (LieHom.inl ℂ g h) (m i)) v)) :
    ∃ z, finsuppTensorFinsupp ℂ ℂ Z.V W.V I J (TensorProduct.map f k z) = y :=
  exists_joint_evaluation_tensor (C := Cp) (D := ℂ ⊗[ℝ] A) (D' := ℂ ⊗[ℝ] B)
    (g := g) (h := h) (I := I) (J := J) (P := (Pprod)) S P Q
    (productPairCoordinates_leftRestriction (A₁ := A) (A₂ := B) P Q)
    (productPairCoordinates_rightRestriction (A₁ := A) (A₂ := B) P Q)
    hA hB p q (Q₁ := Pp) (Q₂ := Qq) Z W hP hQ e
    (productParabolic_intertwines_left_lie (A := A) (B := B) p q Pp Qq hC Z W S e he)
    (productParabolic_intertwines_right_lie (A := A) (B := B) p q Pp Qq hC Z W S e he)
    (productParabolic_leftRestrictedPoint (A := A) (B := B) p q Pp Qq hC Z W S e he)
    (productParabolic_rightRestrictedPoint (A := A) (B := B) p q Pp Qq hC Z W S e he)
    m n f k hf hk hf' hk' v y hy

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- If the separate and joint enveloping evaluations are separating and
finitely supported, the canonical product coinduction map is bijective. -/
theorem exists_productCoinduction_equiv_of_evaluations
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (m : I → U g) (n : J → U h)
    (f : (X).V →ₗ[ℂ] (I →₀ Z.V))
    (k : (Y).V →ₗ[ℂ] (J →₀ W.V))
    (E : (R).V →ₗ[ℂ] (I × J →₀ Z.V ⊗[ℂ] W.V))
    (hf : Function.Injective f) (hk : Function.Injective k) (hE : Function.Injective E)
    (hf' : ∀ x i, f x i = toEnveloping p (P := P) Z hP x (m i))
    (hk' : ∀ y j, k y j = toEnveloping q (P := Q) W hQ y (n j)) :
    let S₀ : Representations.{u} (Pprod) := (T)
    let S₁ : Representations.{u} (Pprod) := (R)
    let ev : S₁.V → U (g × h) → Z.V ⊗[ℂ] W.V := (Ev)
    let tmul : (X).V ⊗[ℂ] (Y).V ≃ₗ[ℂ] S₀.V := (eT)

    let joint : S₁.V →ₗ[ℂ] (I × J →₀ Z.V ⊗[ℂ] W.V) := E
    (∀ (v : S₁.V) (i : I) (j : J), joint.toFun v (i, j) = ev v
      (Umap (LieHom.inr ℂ g h) (n j) * Umap (LieHom.inl ℂ g h) (m i))) →

    ∃ F : S₀.V ≃ₗ[ℂ] S₁.V, S₀.Intertwines S₁ F.toLinearMap ∧
      ∀ (a : U g) (b : U h) (v : (X).V) (w : (Y).V),
        ev (F.toFun (tmul.toFun (v ⊗ₜ[ℂ] w)))
          (Umap (LieHom.inr ℂ g h) b * Umap (LieHom.inl ℂ g h) a) =
        toEnveloping p (P := P) Z hP v a ⊗ₜ[ℂ] toEnveloping q (P := Q) W hQ w b := by
  intro S₀ S₁ ev tmul joint hE'
  obtain ⟨F, hF, hEval⟩ := exists_productCoinduction_map (A := A) (B := B) p q
    (P := P) (Q := Q) (Pp := Pp) (Qq := Qq) Z W hP hQ hC hR
  have hbij : Function.Bijective F := by
    refine bijective_of_joint_coordinates (I := I) (J := J) tmul F f k joint hf hk hE ?_ ?_
    · intro x y i j
      exact ((hE' (F (tmul (x ⊗ₜ[ℂ] y))) i j).trans (hEval (m i) (n j) x y)).trans
        (congrArg₂ (fun (u : Z.V) (v : W.V) ↦ u ⊗ₜ[ℂ] v) (hf' x i).symm (hk' y j).symm)
    · obtain ⟨e, he, haction⟩ := exists_coinduction_counit
        (D := Cp) (l := g × h) (L := (Pprod))
        (M := productParabolicPair (A := A) (B := B) p q Pp Qq) (pq) (ZW) hR
      intro v
      exact product_coordinates_mem_range (A := A) (B := B) (I := I) (J := J) p q
        (P := P) (Q := Q) (Pp := Pp) (Qq := Qq) Z W hP hQ hC S₁ e he hA hB
        m n f k hf hk hf' hk' v (joint v) (fun i j ↦ (hE' v i j).trans (haction _ v).symm)
  exact ⟨LinearEquiv.ofBijective F hbij, hF, hEval⟩

private theorem exists_graded_complement_basis
    [Finite I] [Finite J] [LinearOrder I] [LinearOrder J] [LinearOrder (I ⊕ J)]
    {N₁ : Submodule ℂ g} {N₂ : Submodule ℂ h}
    (b₁ : Module.Basis I ℂ N₁) (b₂ : Module.Basis J ℂ N₂)
    (wt₁ : I → ℂ) (wt₂ : J → ℂ) (z : g) (w : h)
    (hb₁ : ∀ i, ⁅z, (b₁ i : g)⁆ = wt₁ i • (b₁ i : g))
    (hb₂ : ∀ j, ⁅w, (b₂ j : h)⁆ = wt₂ j • (b₂ j : h)) :
    ∃ b : Module.Basis (I ⊕ J) ℂ (N₁.prod N₂),
      (fun i ↦ (b i : g × h)) =
          Sum.elim (fun i ↦ ((b₁ i : g), 0)) (fun j ↦ (0, (b₂ j : h))) ∧
        ∀ i, ⁅(z, w), (b i : g × h)⁆ = Sum.elim wt₁ wt₂ i • (b i : g × h) := by
  obtain ⟨b, hb⟩ := exists_product_complement_basis b₁ b₂
  refine ⟨b, hb, ?_⟩
  intro i
  rw [show (b i : g × h) = _ from congrFun hb i]
  cases i with
  | inl i =>
    change (⁅(z : g), (b₁ i : g)⁆, ⁅(w : h), (0 : h)⁆) =
      (wt₁ i • (b₁ i : g), wt₁ i • (0 : h))
    rw [hb₁, lie_zero, smul_zero]
  | inr i =>
    change (⁅(z : g), (0 : g)⁆, ⁅(w : h), (b₂ i : h)⁆) =
      (wt₂ i • (0 : g), wt₂ i • (b₂ i : h))
    rw [hb₂, lie_zero, smul_zero]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 535000 in
private theorem joint_product_monomial_coordinates
    [Finite I] [Finite J] [LinearOrder I] [LinearOrder J]
    {N₁ : Submodule ℂ g} {N₂ : Submodule ℂ h}
    (h₁ : IsCompl N₁ p.toSubmodule) (h₂ : IsCompl N₂ q.toSubmodule)
    (b₁ : Module.Basis I ℂ N₁) (b₂ : Module.Basis J ℂ N₂)
    (wt₁ : I → ℂ) (wt₂ : J → ℂ) (z : p) (w : q)
    (hb₁ : ∀ i, ⁅(z : g), (b₁ i : g)⁆ = wt₁ i • (b₁ i : g))
    (hb₂ : ∀ j, ⁅(w : h), (b₂ j : h)⁆ = wt₂ j • (b₂ j : h))
    (hn₁ : ∀ i, (wt₁ i).re < 0) (hn₂ : ∀ j, (wt₂ j).re < 0)
    (d₁ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (d₂ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B))
    (hd₁ : P.inclusion d₁ = (z : g)) (hd₂ : Q.inclusion d₂ = (w : h))
    (s₁ s₂ : ℂ) (hs₁ : ∀ u, Z.action z u = s₁ • u) (hs₂ : ∀ v, W.action w v = s₂ • v) :
    let S₁ : Representations.{u} (Pprod) := (R)
    let ev : S₁.V → U (g × h) → Z.V ⊗[ℂ] W.V := (Ev)
    ∃ E : S₁.V →ₗ[ℂ] (Multiset I × Multiset J →₀ Z.V ⊗[ℂ] W.V),
      Function.Injective E ∧ ∀ v i j, E v (i,j) = ev v
        (Umap (LieHom.inr ℂ g h)
          (envelopingAntipode (pbwMonomial ℂ h (fun j ↦ (b₂ j : h)) (j.sort (· ≤ ·)))) *
         Umap (LieHom.inl ℂ g h)
          (envelopingAntipode (pbwMonomial ℂ g (fun i ↦ (b₁ i : g)) (i.sort (· ≤ ·))))) := by
  intro S₁ ev
  let order : LinearOrder (I ⊕ J) := LinearOrder.lift'
    (toLex : I ⊕ J → I ⊕ₗ J) toLex.injective
  let _ : LE (I ⊕ J) := order.toLE
  have hi (a b : I) : Sum.inl a ≤ (Sum.inl b : I ⊕ J) ↔ a ≤ b := Sum.Lex.inl_le_inl_iff
  have hj (a b : J) : Sum.inr a ≤ (Sum.inr b : I ⊕ J) ↔ a ≤ b := Sum.Lex.inr_le_inr_iff
  have hij (a : I) (b : J) : Sum.inl a ≤ (Sum.inr b : I ⊕ J) := Sum.Lex.inl_le_inr a b
  obtain ⟨b, hb, hT⟩ := exists_graded_complement_basis b₁ b₂ wt₁ wt₂ (z : g) (w : h) hb₁ hb₂
  let T₀ := productParabolicEquiv p q (z, w)
  have hn (i : I ⊕ J) : (Sum.elim wt₁ wt₂ i).re < 0 := by
    cases i with
    | inl i => exact hn₁ i
    | inr j => exact hn₂ j
  obtain ⟨d, hd⟩ := exists_product_grading_tangent p q P Q z w d₁ d₂ hd₁ hd₂
  exact exists_product_opposite_monomial_evaluation (B := Cp) (I := I) (J := J)
    (pq) (P := (Pprod)) (Q := productParabolicPair (A := A) (B := B) p q Pp Qq) (ZW) hR
    (isCompl_product_parabolic p q h₁ h₂) b (fun i ↦ (b₁ i : g)) (fun j ↦ (b₂ j : h)) hb
    hi hj hij (Sum.elim wt₁ wt₂) T₀ hT hn d hd (s₁ + s₂)
    (productParabolicCoefficient_grading p q Pp Qq hC Z W z w s₁ s₂ hs₁ hs₂)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 620000 in
/-- For opposite complements with negative compact grading, rational
coinduction for the product parabolic is the external tensor product of
the two rational coinductions. The isomorphism is characterized by the
two enveloping evaluations, including the inducing counit at the units. -/
theorem exists_productCoinduction_equiv
    [Finite I] [Finite J] [LinearOrder I] [LinearOrder J]
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    {N₁ : Submodule ℂ g} {N₂ : Submodule ℂ h}
    (h₁ : IsCompl N₁ p.toSubmodule) (h₂ : IsCompl N₂ q.toSubmodule)
    (b₁ : Module.Basis I ℂ N₁) (b₂ : Module.Basis J ℂ N₂)
    (wt₁ : I → ℂ) (wt₂ : J → ℂ) (z : p) (w : q)
    (hb₁ : ∀ i, ⁅(z : g), (b₁ i : g)⁆ = wt₁ i • (b₁ i : g))
    (hb₂ : ∀ j, ⁅(w : h), (b₂ j : h)⁆ = wt₂ j • (b₂ j : h))
    (hn₁ : ∀ i, (wt₁ i).re < 0) (hn₂ : ∀ j, (wt₂ j).re < 0)
    (d₁ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (d₂ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] B))
    (hd₁ : P.inclusion d₁ = (z : g)) (hd₂ : Q.inclusion d₂ = (w : h))
    (s₁ s₂ : ℂ) (hs₁ : ∀ u, Z.action z u = s₁ • u) (hs₂ : ∀ v, W.action w v = s₂ • v) :
    let S₀ : Representations.{u} (Pprod) := (T)
    let S₁ : Representations.{u} (Pprod) := (R)
    let ev : S₁.V → U (g × h) → Z.V ⊗[ℂ] W.V := (Ev)
    let tmul : (X).V ⊗[ℂ] (Y).V ≃ₗ[ℂ] S₀.V := (eT)

    ∃ F : S₀.V ≃ₗ[ℂ] S₁.V, S₀.Intertwines S₁ F.toLinearMap ∧
      ∀ (a : U g) (b : U h) (v : (X).V) (u : (Y).V),
        ev (F.toFun (tmul.toFun (v ⊗ₜ[ℂ] u)))
          (Umap (LieHom.inr ℂ g h) b * Umap (LieHom.inl ℂ g h) a) =
        toEnveloping p (P := P) Z hP v a ⊗ₜ[ℂ] toEnveloping q (P := Q) W hQ u b := by
  intro S₀ S₁ ev tmul
  have hfirst := exists_opposite_monomial_evaluation p (P := P) Z hP h₁ b₁ wt₁ z hb₁ hn₁ d₁ hd₁ s₁ hs₁
  obtain ⟨f, hf, hef⟩ := hfirst
  have hsecond := exists_opposite_monomial_evaluation q (P := Q) W hQ h₂ b₂ wt₂ w hb₂ hn₂ d₂ hd₂ s₂ hs₂
  obtain ⟨k, hk, hek⟩ := hsecond
  have hMoments := joint_product_monomial_coordinates (A := A) (B := B) (I := I) (J := J)
    p q (P := P) (Q := Q) (Pp := Pp) (Qq := Qq) Z W hC hR
    h₁ h₂ b₁ b₂ wt₁ wt₂ z w hb₁ hb₂ hn₁ hn₂ d₁ d₂ hd₁ hd₂ s₁ s₂ hs₁ hs₂
  obtain ⟨E, hE, heE⟩ := hMoments
  exact exists_productCoinduction_equiv_of_evaluations (A := A) (B := B)
    (I := Multiset I) (J := Multiset J) p q (P := P) (Q := Q) (Pp := Pp) (Qq := Qq)
    Z W hP hQ hC hR hA hB
    (fun a : Multiset I ↦ envelopingAntipode
      (pbwMonomial ℂ g (fun i ↦ (b₁ i : g)) (a.sort (· ≤ ·))))
    (fun c : Multiset J ↦ envelopingAntipode
      (pbwMonomial ℂ h (fun j ↦ (b₂ j : h)) (c.sort (· ≤ ·))))
    f k E hf hk hE hef hek heE

include hQ in
/-- Rational coinduction for a product parabolic with the whole second
Lie algebra is the tensor product of the first coinduction with the
unchanged second module. -/
theorem exists_productCoinduction_equiv_of_whole_second
    [Finite I] [LinearOrder I]
    (hA : AlgebraicPointsSeparate (ℂ ⊗[ℝ] A))
    (hB : AlgebraicPointsSeparate (ℂ ⊗[ℝ] B))
    (hi : (q.incl.toLinearMap.rTensor (ℂ ⊗[ℝ] B)).comp Qq.adjoint.coact =
      Q.adjoint.coact.comp q.incl.toLinearMap)
    (hq : q.incl.comp Qq.inclusion = Q.inclusion)
    (hs : Function.Surjective q.incl) (N : Representations.{u} Q)
    {N₁ : Submodule ℂ g} (h₁ : IsCompl N₁ p.toSubmodule)
    (b₁ : Module.Basis I ℂ N₁) (wt₁ : I → ℂ) (z : p)
    (hb₁ : ∀ i, ⁅(z : g), (b₁ i : g)⁆ = wt₁ i • (b₁ i : g))
    (hn₁ : ∀ i, (wt₁ i).re < 0)
    (d₁ : AlgebraicGroupLieAlgebra ℂ (ℂ ⊗[ℝ] A))
    (hd₁ : P.inclusion d₁ = (z : g))
    (s₁ : ℂ) (hs₁ : ∀ u, Z.action z u = s₁ • u) :
    let W₀ := (Representations.restrictLieFunctor q.incl hq hi).obj N
    let V₀ := productParabolicCoefficient p q Pp Qq hC Z W₀
    Nonempty (productPairTensor P Q hC (X) N ≅
      productComparisonCoinduced (D := Cp) (k := g × h) (L := (Pprod))
        (M := productParabolicPair p q Pp Qq) (pq) V₀ hR) := by
  let W₀ := (Representations.restrictLieFunctor q.incl hq hi).obj N
  have hqtop : q.toSubmodule = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨y, rfl⟩ := hs x
    exact y.property
  have h₂ : IsCompl (⊥ : Submodule ℂ h) q.toSubmodule := by
    rw [hqtop]
    exact isCompl_bot_top
  let b₂ : Module.Basis PEmpty.{u+1} ℂ (⊥ : Submodule ℂ h) :=
    Module.Basis.empty (⊥ : Submodule ℂ h)
  have hproduct := exists_productCoinduction_equiv (A := A) (B := B)
    (I := I) (J := PEmpty.{u+1}) p q (P := P) (Q := Q) (Pp := Pp) (Qq := Qq)
    Z W₀ hP hQ hC hR hA hB
    h₁ h₂ b₁ b₂ wt₁ (fun _ ↦ 0) z 0 hb₁ (fun i ↦ nomatch i) hn₁ (fun i ↦ nomatch i)
    d₁ 0 hd₁ (by simp) s₁ 0 hs₁ (by simp)
  obtain ⟨f, hf, _⟩ := hproduct
  let ef := Representations.isoOfLinearEquiv f hf
  let eN := evaluationIsoOfSurjectiveInclusion q Q Qq hQ hi hq hs N
  exact ⟨productPairTensorIso P Q hC (Iso.refl (X)) eN.symm ≪≫ ef⟩

end ClassicalFPP.RationalCoinduction
