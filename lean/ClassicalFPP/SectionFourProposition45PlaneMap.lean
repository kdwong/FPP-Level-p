import ClassicalFPP.OrdinaryCompactEvaluation
import ClassicalFPP.OrdinaryCompactLeviRestriction
import ClassicalFPP.OrdinaryLinearLeviCoordinates
import ClassicalFPP.SectionFourProposition45OppositeRay

/-! Cancellation of the inducing evaluation on compact intertwiners. -/

noncomputable section

open CategoryTheory ClassicalFPP.RationalComodule
open scoped TensorProduct

namespace ClassicalFPP.SectionFour

section CompactMapCancellation

set_option allowUnsafeReducibility true in
attribute [local reducible] OrdinaryInduction.NormalizedData.parameterFunctor

set_option maxHeartbeats 1200000 in
theorem planeRay_compactMap_eval_zero {A B g l V : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ A V)
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]
    (N : OrdinaryInduction.NormalizedData P Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} Q)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤) :
    let X := (N.parameterFunctor χ hP).obj Z
    let ev := OrdinaryInduction.NormalizedData.parameterEvaluation.{0}
      (A := A) (B := B) (g := g) (l := l) (P := P) (L := Q) N hP χ Z
    letI := d
    letI := X.coaction
    ∀ f : TauCeti.Comodule.Hom ℂ A V X.V,
      (∀ (u : V), ev ((@TauCeti.Comodule.Hom.toLinearMap ℂ A V X.V
        _ _ _ _ _ _ d _ _ X.coaction f) u) = 0) → f = 0 := by
  intro X ev
  letI := d
  letI := X.coaction
  intro f hf
  have hzero := OrdinaryInduction.NormalizedData.parameterEvaluation_compactMap_eq_zero.{0}
    (A := A) (B := B) (g := g) (l := l) (P := P) (L := Q) N hP χ Z hspan (dV := d) f
  apply TauCeti.Comodule.Hom.ext
  intro u
  exact LinearMap.congr_fun (hzero hf) u

/-- Evaluation of a compact intertwiner commutes with the action of an inducing compact point. -/
theorem planeRay_compactMap_eval_atPoint {A B g l V : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ A V)
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]
    (N : OrdinaryInduction.NormalizedData P Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} Q)
    (hχ : (χ.value : B) = 1) (q : B →ₐ[ℂ] ℂ) :
    let X := (N.parameterFunctor χ hP).obj Z
    let ev := N.parameterEvaluation (A := A) hP χ Z
    letI := d
    letI := X.coaction
    ∀ (f : TauCeti.Comodule.Hom ℂ A V X.V) (z : V),
      ev (f (atPoint (q.comp N.parabolicData.compact.coordinate.toAlgHom) d z)) =
        atPoint q Z.coaction (ev (f z)) := by
  intro X ev
  letI := d
  letI := X.coaction
  intro f z
  let p := q.comp N.parabolicData.compact.coordinate.toAlgHom
  have hf := atPoint_natural p f.toLinearMap f.map_coact z
  exact (congrArg ev hf.symm).trans (N.parameterEvaluation_atPoint hP χ Z hχ q (f z)).symm

/-- Pointwise compact equivariance determines a family of comodule maps with prescribed evaluations. -/
theorem planeRay_compactFamily_from_points {A V W I : Type} [CommRing A] [HopfAlgebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (hA : AlgebraicPointsSeparate A) (c : TauCeti.Comodule ℂ A V) (d : TauCeti.Comodule ℂ A W)
    (F : I → V →ₗ[ℂ] W)
    (hF : ∀ i (q : A →ₐ[ℂ] ℂ) v, F i (atPoint q c v) = atPoint q d (F i v)) :
    letI := c
    letI := d
    ∃ f : I → TauCeti.Comodule.Hom ℂ A V W, ∀ i v, f i v = F i v := by
  letI := c
  letI := d
  exact ⟨fun i ↦ ⟨F i, colinear_of_algebraicPoints hA (F i) (hF i)⟩, fun _ _ ↦ rfl⟩

/-- Vanishing after a surjective change of compact vectors forces the inducing evaluation to vanish. -/
theorem planeRay_compactMap_eval_zero_of_surjective {A B g l V : Type}
    [CommRing A] [HopfAlgebra ℂ A] [CommRing B] [HopfAlgebra ℂ B]
    [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
    [AddCommGroup V] [Module ℂ V] (d : TauCeti.Comodule ℂ A V)
    {P : GKCoordinates A g} [P.Presentation] {Q : GKCoordinates B l} [Q.Presentation]
    (N : OrdinaryInduction.NormalizedData P Q) (hP : EnvelopingCoaction.PreservesBracket P.adjoint)
    (χ : PairCharacter N.parabolicData.parabolicPair) (Z : Representations.{0} Q)
    (hspan : N.parabolicData.parabolic.toSubmodule ⊔ P.inclusion.range.toSubmodule = ⊤)
    (L : V →ₗ[ℂ] V) (hL : Function.Surjective L) :
    let X := (N.parameterFunctor χ hP).obj Z
    let ev := N.parameterEvaluation (A := A) hP χ Z
    letI := d
    letI := X.coaction
    ∀ f : TauCeti.Comodule.Hom ℂ A V X.V, (∀ z, ev (f (L z)) = 0) → f = 0 := by
  intro X ev
  letI := d
  letI := X.coaction
  intro f hf
  apply planeRay_compactMap_eval_zero d N hP χ Z hspan f
  intro z
  obtain ⟨w, hw⟩ := hL z
  exact (congrArg (fun u ↦ ev (f u)) hw).symm.trans (hf w)

/-- A change of compact vectors carries vanishing on the prescribed weight to the transported map. -/
theorem planeRay_transport_weight_vanishing {V W : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A B L : Module.End ℂ V) (eval F : V →ₗ[ℂ] W) (ell : W →ₗ[ℂ] ℂ) (t : ℂ)
    (hL : ∀ v, L (A v) = B (L v)) (hF : ∀ v, F v = eval (L v))
    (hvanish : ∀ v, B v = t • v → ell (eval v) = 0) :
    ∀ v, A v = t • v → ell (F v) = 0 := by
  intro v hv
  have h := (hL v).symm.trans ((congrArg L hv).trans (L.map_smul t v))
  exact (congrArg ell (hF v)).trans (hvanish (L v) h)

/-- A point with identity matrix on a paired Levi factor acts as the identity on that plane. -/
theorem planeRay_planePoint_identity {O g Q : Type} [CommRing O] [HopfAlgebra ℝ O]
    [LieRing g] [LieAlgebra ℂ g] [Fintype Q] [DecidableEq Q]
    (F : Q → Type) [∀ q, Fintype (F q)] [∀ q, DecidableEq (F q)]
    {P : GKCoordinates (ℂ ⊗[ℝ] O) g} [P.Presentation]
    (D : OrdinaryInduction.LinearLeviCoordinates F P)
    (k : OrdinaryInduction.LinearLeviPlaneIndices F)
    (b : (ℂ ⊗[ℝ] O) →ₐ[ℂ] ℂ)
    (h : (((D.matrix k.val).map (Algebra.TensorProduct.includeRight : O →ₐ[ℝ] (ℂ ⊗[ℝ] O))).map b) = 1) :
    RealPlane.planeOrthogonalGenericMatrix.map (b.comp (D.compact k).toAlgHom) = 1 := by
  let M := (D.matrix k.val).map (Algebra.TensorProduct.includeRight : O →ₐ[ℝ] (ℂ ⊗[ℝ] O))
  let e := D.planeIndex k
  have hG : (M.submatrix e e).map b = 1 := by
    change (M.map b).submatrix e e = 1
    exact (congrArg (fun N : Matrix (F k.val) (F k.val) ℂ ↦ N.submatrix e e) h).trans
      (Matrix.submatrix_one_equiv e)
  have hconst (N : Matrix (Fin 2) (Fin 2) ℂ) : (N.map (algebraMap ℂ (ℂ ⊗[ℝ] O))).map b = N :=
    Matrix.ext fun i j ↦ b.commutes (N i j)
  have hm := congrArg (fun N : Matrix (Fin 2) (Fin 2) (ℂ ⊗[ℝ] O) ↦ N.map b) (D.compact_matrix k)
  change (RealPlane.planeOrthogonalGenericMatrix.map (D.compact k).toAlgHom).map b = 1
  refine hm.trans ?_
  rw [Matrix.map_mul, Matrix.map_mul, hconst, hconst]
  change RealPlane.planeIsotropicChangeInverse * (M.submatrix e e).map b *
    RealPlane.planeIsotropicChange = 1
  rw [hG, mul_one, RealPlane.planeIsotropicChange_inverse_mul]

/-- A diagonal change of sign fixes every Levi fibre disjoint from its support. -/
theorem planeRay_sign_frame_fibre_identity {r s : ℕ} (hs : 2 * s ≤ r)
    (U : Finset (Fin r))
    (a : WithConv (((ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra r)) →ₐ[ℂ] ℂ))
    (b : (ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs) →ₐ[ℂ] ℂ)
    (hFrame : centralOrdinaryFramePoint hs * a =
      WithConv.toConv (b.comp (centralOriginalOrdinaryComplexRestriction s hs).toAlgHom) *
        centralOrdinaryFramePoint hs)
    (hDiag : (compactComplexDefiningMatrix r).map a.ofConv =
      Matrix.diagonal (fun j : Fin r ⊕ Fin r ↦ if Sum.elim id id j ∈ U then (-1 : ℂ) else 1))
    (q : Fin (r - s))
    (hAxis : ∀ i : {i : Fin r // centralSplitAxis s hs i = q}, i.val ∉ U) :
    (centralOrdinaryComplexFiberCoefficient s hs q).map b = 1 := by
  rw [centralOrdinaryFramePoint_fibreMatrix hs b a hFrame, hDiag]
  let e : {i : Fin r // centralSplitAxis s hs i = q} → Fin r ⊕ Fin r := fun u ↦ Sum.inl u.val
  rw [Matrix.submatrix_diagonal _ e (Sum.inl_injective.comp Subtype.val_injective)]
  have hconst : (fun j : Fin r ⊕ Fin r ↦ if Sum.elim id id j ∈ U then (-1 : ℂ) else 1) ∘ e =
      fun _ : {i : Fin r // centralSplitAxis s hs i = q} ↦ (1 : ℂ) := funext fun u ↦ if_neg (hAxis u)
  exact (congrArg Matrix.diagonal hconst).trans Matrix.diagonal_one

end CompactMapCancellation

end ClassicalFPP.SectionFour
