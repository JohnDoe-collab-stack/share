/-!
# Strictly positive finite arities

An arity is a finite ordered family of input sorts.  Positions and families of
values over those positions are generated from that family; no numerical
index or externally supplied well-formedness predicate participates in their
constitution.
-/

set_option autoImplicit false

namespace ConstitutiveSearch
namespace ConstitutiveReconstruction

universe uSort uValue

/-- A strictly positive finite arity over a family of sorts. -/
structure PositiveArity (SortCode : Type uSort) where
  inputs : List SortCode

namespace PositiveArity

/-- A proof-relevant position of a given sort in an ordered arity. -/
inductive Position {SortCode : Type uSort} :
    List SortCode → SortCode → Type uSort
  | head {sort rest} : Position (sort :: rest) sort
  | tail {sort other rest} :
      Position rest sort → Position (other :: rest) sort

/-- A heterogeneous family of values indexed by the ordered inputs of an
arity. -/
inductive Values
    {SortCode : Type uSort}
    (Carrier : SortCode → Type uValue) :
    List SortCode → Type (max uSort uValue)
  | nil : Values Carrier []
  | cons {sort rest} :
      Carrier sort → Values Carrier rest → Values Carrier (sort :: rest)

namespace Values

/-- Read the value designated by an exact proof-relevant position. -/
def lookup
    {SortCode : Type uSort}
    {Carrier : SortCode → Type uValue}
    {inputs : List SortCode}
    {sort : SortCode} :
    Values Carrier inputs → Position inputs sort → Carrier sort
  | .cons value _, .head => value
  | .cons _ tail, .tail position => tail.lookup position

/-- Map a heterogeneous value family pointwise. -/
def map
    {SortCode : Type uSort}
    {Source Target : SortCode → Type uValue}
    (transform : (sort : SortCode) → Source sort → Target sort) :
    {inputs : List SortCode} → Values Source inputs → Values Target inputs
  | _, .nil => .nil
  | _, .cons value tail =>
      .cons (transform _ value) (tail.map transform)

@[simp] theorem lookup_map
    {SortCode : Type uSort}
    {Source Target : SortCode → Type uValue}
    (transform : (sort : SortCode) → Source sort → Target sort)
    {inputs : List SortCode}
    (values : Values Source inputs)
    {sort : SortCode}
    (position : Position inputs sort) :
    (values.map transform).lookup position =
      transform sort (values.lookup position) := by
  induction position with
  | head => cases values; rfl
  | tail position inductionHypothesis =>
      cases values with
      | cons _ tail => exact inductionHypothesis tail

end Values
end PositiveArity
end ConstitutiveReconstruction
end ConstitutiveSearch

/- AXIOM_AUDIT_BEGIN -/
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.PositiveArity
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.PositiveArity.Position
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.PositiveArity.Values
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.PositiveArity.Values.lookup
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.PositiveArity.Values.map
#print axioms ConstitutiveSearch.ConstitutiveReconstruction.PositiveArity.Values.lookup_map
/- AXIOM_AUDIT_END -/
