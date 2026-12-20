import ClassicalFPP.SectionFourCentralHalfRootResidualTau
import ClassicalFPP.SectionFourCentralZeroCompactRestriction
import ClassicalFPP.SectionFourCentralZeroCompactSigns
import ClassicalFPP.SectionFourCompactLeviComplexEvaluation

/-! Residual signs act trivially on the nonzero-content compact factor. -/

noncomputable section
open Matrix TauCeti.Comodule ClassicalFPP.RationalComodule
open scoped Classical TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 400000

namespace ClassicalFPP.SectionFour

private theorem compactLevi_definingMatrix_counit (m : ℕ) (c : Fin m → ℝ) :
    (compactLeviComplexDefiningMatrix m c).map
      (Bialgebra.counitAlgHom ℂ (ℂ ⊗[ℝ] compactLeviCoordinateAlgebra m c)) = 1 := by
  ext i k
  have h := congrArg (fun X ↦ X i k) (compactLeviComplexDefiningMatrix_restriction m c)
  change Coalgebra.counit (R := ℂ) (compactLeviComplexDefiningMatrix m c i k) = _
  calc
    _ = Coalgebra.counit (R := ℂ)
        ((compactLeviComplexRestriction m c) (compactComplexDefiningMatrix m i k)) :=
      congrArg (Coalgebra.counit (R := ℂ)) h
    _ = Coalgebra.counit (R := ℂ) (compactComplexDefiningMatrix m i k) :=
      CoalgHomClass.counit_comp_apply (compactLeviComplexRestriction m c) _
    _ = _ := compactComplexDefiningMatrix_counit m i k

private theorem matrixMap_bialg_point
    {A B X Y : Type*} [CommRing A] [HopfAlgebra ℂ A]
    [CommRing B] [HopfAlgebra ℂ B]
    (M : Matrix X Y A) (f : A →ₐc[ℂ] B) (p : B →ₐ[ℂ] ℂ) :
    (M.map f).map p = M.map (p.comp f.toAlgHom) := rfl

variable {n s j b : ℕ} (mu : Fin n → ℤ) (hs : 2 * s ≤ n)
local notation "c" => signedContent mu
local notation "e" => zeroContentProductAxes c
local notation "m" => (nonzeroContentIndexSet c).card
local notation "c₁" => c ∘ (e).symm ∘ Sum.inl
local notation "Phi" => zeroContentProductComplexHopfEquiv c
local notation "A₁" => ℂ ⊗[ℝ] compactLeviCoordinateAlgebra m (c₁)
local notation "O" => ℂ ⊗[ℝ] centralOriginalOrdinaryCompactCoordinateAlgebra s hs
local notation "T" => ℂ ⊗[ℝ] centralOriginalCommonCompactCoordinateAlgebra s hs mu
local notation "L" => centralOriginalCommonLeviComplexRestriction s hs mu
local notation "rho" => centralOriginalCommonOrdinaryComplexRestriction s hs mu
local notation "axes" => (fun i : Fin m ↦ (e).symm (.inl i))

/-- The actual nonzero-content compact factor restricted to the same
full common compact Cartan. -/
def centralNonzeroCompactRestriction : A₁ →ₐc[ℂ] T :=
  (L).comp (originalCompactProductLeftCoordinate n c (e) (Phi))

private theorem nonzeroRestriction_definingMatrix :
    (compactLeviComplexDefiningMatrix m (c₁)).map (centralNonzeroCompactRestriction mu hs) =
      ((compactComplexDefiningMatrix n).map (centralOriginalCommonComplexRestriction s hs mu)).submatrix
        (Sum.map (axes) (axes)) (Sum.map (axes) (axes)) := by
  have hleft := originalCompactProductLeftCoordinate_definingMatrix c (e) (Phi)
    (zeroContentProductComplexHopfEquiv_matrix c)
  calc
    _ = ((compactLeviComplexDefiningMatrix m (c₁)).map
        (originalCompactProductLeftCoordinate n c (e) (Phi))).map (L) := rfl
    _ = ((compactLeviComplexDefiningMatrix n c).submatrix
        (Sum.map (axes) (axes)) (Sum.map (axes) (axes))).map (L) := by rw [hleft]
    _ = ((compactLeviComplexDefiningMatrix n c).map (L)).submatrix
        (Sum.map (axes) (axes)) (Sum.map (axes) (axes)) := rfl
    _ = _ := by rw [centralCommon_content_definingMatrix s hs mu]

private theorem commonOrdinary_definingMatrix :
    (centralOriginalOrdinaryComplexGenericMatrix s hs).map (rho) =
      (compactComplexDefiningMatrix n).map (centralOriginalCommonComplexRestriction s hs mu) := by
  ext i k
  have hm := congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) O ↦ (rho) (X i k))
    (centralOriginalOrdinaryComplexGenericMatrix_restriction s hs)
  have hc := congrArg
    (fun f : (ℂ ⊗[ℝ] compactSymplecticCoordinateAlgebra n) →ₐc[ℂ] T ↦
      f (compactComplexDefiningMatrix n i k))
    (centralOriginalCommonOrdinaryComplex_comp s hs mu)
  exact hm.trans hc

variable (hlen : 2 * s + j + b = n)
  (hform : ∀ i, mu i =
    if i.val < s + j then 1 else if i.val < s + j + b then 0 else -1)

include hlen hform

omit hlen hform in
private theorem repeatedDiagonal_submatrix_identity
    {r t : ℕ} (a : Fin t → Fin r) (ha : Function.Injective a)
    (eps : Fin r → ℂ) (heps : ∀ i, eps (a i) = 1) :
    (Matrix.fromBlocks (Matrix.diagonal eps) 0 0 (Matrix.diagonal eps)).submatrix
      (Sum.map a a) (Sum.map a a) = 1 := by
  ext (i | i) (k | k) <;> by_cases hik : i = k <;>
    simp [Matrix.submatrix_apply, Matrix.fromBlocks, heps, ha.eq_iff,
      Matrix.one_apply, hik]

omit hlen hform in
theorem centralCommon_residual_point_matrix
    (p : T →ₐ[ℂ] ℂ)
    (U : centralOrdinaryCompactFiberGroups s hs ℂ)
    (hU : centralOrdinaryCompactComplexFiberPoint s hs U = p.comp (rho).toAlgHom)
    (hplanes : ∀ q : Fin (n - s), q.val < s → (U q).val = 1) :
    ((compactComplexDefiningMatrix n).map
        (centralOriginalCommonComplexRestriction s hs mu)).map p =
      Matrix.fromBlocks
        (Matrix.diagonal (centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (U q).val)).diag)
        0 0
        (Matrix.diagonal (centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (U q).val)).diag) := by
  calc
    _ = ((centralOriginalOrdinaryComplexGenericMatrix s hs).map (rho)).map p :=
      congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) T ↦ X.map p)
        (commonOrdinary_definingMatrix mu hs).symm
    _ = (centralOriginalOrdinaryComplexGenericMatrix s hs).map (p.comp (rho).toAlgHom) :=
      matrixMap_bialg_point (centralOriginalOrdinaryComplexGenericMatrix s hs) (rho) p
    _ = (centralOriginalOrdinaryComplexGenericMatrix s hs).map
        (centralOrdinaryCompactComplexFiberPoint s hs U) :=
      congrArg (fun f : O →ₐ[ℂ] ℂ ↦
        (centralOriginalOrdinaryComplexGenericMatrix s hs).map f) hU.symm
    _ = _ := centralResidualCompact_point_matrix s hs U hplanes

omit hlen hform in
private theorem nonzeroRestriction_point_matrix_of_full
    (p : T →ₐ[ℂ] ℂ) (eps : Fin n → ℂ)
    (heps : ∀ i : Fin m, eps ((axes) i) = 1)
    (hfull : ((compactComplexDefiningMatrix n).map
        (centralOriginalCommonComplexRestriction s hs mu)).map p =
      Matrix.fromBlocks (Matrix.diagonal eps) 0 0 (Matrix.diagonal eps)) :
    (compactLeviComplexDefiningMatrix m (c₁)).map
      (p.comp (centralNonzeroCompactRestriction mu hs).toAlgHom) = 1 := by
  have h := congrArg
    (fun X : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) T ↦ X.map p)
    (nonzeroRestriction_definingMatrix mu hs)
  calc
    _ = (((compactComplexDefiningMatrix n).map
        (centralOriginalCommonComplexRestriction s hs mu)).map p).submatrix
          (Sum.map (axes) (axes)) (Sum.map (axes) (axes)) := h
    _ = (Matrix.fromBlocks (Matrix.diagonal eps) 0 0 (Matrix.diagonal eps)).submatrix
        (Sum.map (axes) (axes)) (Sum.map (axes) (axes)) :=
      congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ ↦
        X.submatrix (Sum.map (axes) (axes)) (Sum.map (axes) (axes))) hfull
    _ = 1 := repeatedDiagonal_submatrix_identity (axes)
      (fun _ _ h ↦ Sum.inl.inj ((e).symm.injective h)) eps heps

/-- A point with identity matrices on every paired plane induces the
identity point on the entire nonzero-content compact factor. -/
theorem centralNonzeroCompactRestriction_point_eq_counit
    (p : T →ₐ[ℂ] ℂ)
    (hpaired : ∀ q : Fin (n - s), q.val < s →
      (centralOrdinaryComplexFiberCoefficient s hs q).map
        (p.comp (rho).toAlgHom) = 1) :
    p.comp (centralNonzeroCompactRestriction mu hs).toAlgHom = Bialgebra.counitAlgHom ℂ A₁ := by
  obtain ⟨U, hU⟩ := centralOrdinaryCompactComplexFiberPoint_surjective s hs
    (p.comp (rho).toAlgHom)
  have hplanes := pairedFiber_identity_of_point s hs (p.comp (rho).toAlgHom) U hU hpaired
  let eps := (centralOrdinaryCompactFiberAssembly s hs (fun q ↦ (U q).val)).diag
  have hone (i : Fin m) : eps ((axes) i) = 1 := by
    apply pairedAxis_sign_one s hs U hplanes
    by_contra hpair
    have ha : ¬((axes) i).val < s := fun h ↦ hpair (Or.inl h)
    have hb : ((axes) i).val < n - s := lt_of_not_ge (fun h ↦ hpair (Or.inr h))
    apply zeroContentProductAxes_nonzero c i
    rw [central_normal_signedContent mu hlen hform, if_neg ha, if_pos hb]
  have hm := nonzeroRestriction_point_matrix_of_full mu hs p eps hone
    (centralCommon_residual_point_matrix mu hs p U hU hplanes)
  exact compactLeviComplexCoordinate_ext m (c₁)
    (hm.trans (compactLevi_definingMatrix_counit m (c₁)).symm)

/-- Every rational representation of the nonzero-content compact
factor is fixed at these same residual points. -/
theorem centralNonzeroCompactRestriction_atPoint
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (d : RationalRepresentation (compactLeviCoordinateAlgebra m (c₁)) V)
    (p : T →ₐ[ℂ] ℂ)
    (hpaired : ∀ q : Fin (n - s), q.val < s →
      (centralOrdinaryComplexFiberCoefficient s hs q).map
        (p.comp (rho).toAlgHom) = 1) (v : V) :
    atPoint p (corestrictRationalComodule (centralNonzeroCompactRestriction mu hs).toCoalgHom d) v = v := by
  have hp := centralNonzeroCompactRestriction_point_eq_counit mu hs hlen hform p hpaired
  have hc : atPoint (Bialgebra.counitAlgHom ℂ A₁) d v = v := by
    letI := d
    exact counit_component v
  exact (pairCoordinate_corestrict_atPoint (centralNonzeroCompactRestriction mu hs) d p v).trans
    ((congrArg (fun f : A₁ →ₐ[ℂ] ℂ ↦ atPoint f d v) hp).trans hc)

end ClassicalFPP.SectionFour
