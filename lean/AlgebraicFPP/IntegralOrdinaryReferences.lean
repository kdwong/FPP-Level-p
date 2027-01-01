import SharedGK.Modules.Basic
import AlgebraicFPP.IntegralDiscreteFlags

/-! Specializations of the external results used in §§6.2–6.3.
See verification/IntegralOrdinaryReferences.md for the parameters,
normalizations and the scope of each statement. The proof of the
implication from the four statements is independent of their admission. -/

namespace ClassicalFPP.SectionSix

/-- Lemma 6.3 and Proposition 6.4 on the residual factor. -/
theorem integral_projection_of_induction
    (q : IntegralOrdinaryCorrespondence) (h : InvolutiveCriterion)
    (u : OnDiscreteFlags unitaryOnFaces) (a : OnDiscreteFlags ordinaryIntegrals) :
    IntegralProjectionTheorem :=
  integral_projection_of_standard q h (standard_intertwiners_of_discrete_flags u a)

namespace External

/-- Davis–Mason-Brown, Lemma 2.4, restricted to real infinitesimal character. -/
axiom hermitian_involution : InvolutiveCriterion

/-- Salamanca-Riba–Vogan, Propositions 4.1(c), 4.2 and Theorem 4.3.
Only the ordinary quotient at the given continuous parameter is used. -/
axiom ordinary_quotient : IntegralOrdinaryCorrespondence

/-- Unitary parabolic induction of the discrete coefficient at zero, on
compact-finite vectors. See Knapp–Stein II, §§1, 13, Theorem 13.4. -/
axiom unitary_induction : OnDiscreteFlags unitaryOnFaces

/-- Knapp–Stein II, Theorem 6.6, (7.10), Theorem 8.4 and Proposition 8.5,
with compatible normalization in stages as in Arthur, Theorem 2.1.
The positive image statement on a simple tempered coefficient is
Adams–van Leeuwen–Trapa–Vogan, Propositions 6.6(2), 14.2 and (14.3a). -/
axiom normalized_integrals : OnDiscreteFlags ordinaryIntegrals

end External

/-- The integral projection with trivial common full rotation. -/
theorem integral_projection : IntegralProjectionTheorem :=
  integral_projection_of_induction External.ordinary_quotient External.hermitian_involution
    External.unitary_induction External.normalized_integrals

#print axioms integral_projection_of_induction
#print axioms integral_projection
end ClassicalFPP.SectionSix
