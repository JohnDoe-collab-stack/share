import Init

/- The proposition-valued definitions below are intentionally transparent,
   and the independent input families intentionally keep distinct universes. -/
set_option linter.defProp false
set_option linter.checkUnivs false

namespace StrongPerimetralTurning

universe uE uI uK uD uP uN uEnd uLoop uA uB uV

/-! ## Positive circular presentation -/

structure LocalNode
    (Explicit : Type uE)
    (Implicit : Type uI)
    (Compatible : Implicit → Explicit → Type uK)
    (Difference : Type uD)
    (Provenance : Difference → Type uP) where
  explicit : Explicit
  implicit : Implicit
  difference : Difference
  provenance : Provenance difference
  internallyCompatible : Compatible implicit explicit

inductive PerimeterSpine
    {Explicit : Type uE}
    {Implicit : Type uI}
    (Compatible : Implicit → Explicit → Type uK)
    {Difference : Type uD}
    {Provenance : Difference → Type uP} :
    LocalNode Explicit Implicit Compatible Difference Provenance → Type _
  | boundary
      (node : LocalNode Explicit Implicit Compatible Difference Provenance) :
      PerimeterSpine Compatible node
  | advance
      {node nextNode :
        LocalNode Explicit Implicit Compatible Difference Provenance}
      (nextCompatible : Compatible node.implicit nextNode.explicit)
      (tail : PerimeterSpine Compatible nextNode) :
      PerimeterSpine Compatible node

namespace PerimeterSpine

def startNode
    {Explicit : Type uE}
    {Implicit : Type uI}
    {Compatible : Implicit → Explicit → Type uK}
    {Difference : Type uD}
    {Provenance : Difference → Type uP}
    {node : LocalNode Explicit Implicit Compatible Difference Provenance}
    (_ : PerimeterSpine Compatible node) :
    LocalNode Explicit Implicit Compatible Difference Provenance :=
  node

def finalNode
    {Explicit : Type uE}
    {Implicit : Type uI}
    {Compatible : Implicit → Explicit → Type uK}
    {Difference : Type uD}
    {Provenance : Difference → Type uP}
    {node : LocalNode Explicit Implicit Compatible Difference Provenance} :
    PerimeterSpine Compatible node →
      LocalNode Explicit Implicit Compatible Difference Provenance
  | .boundary node => node
  | .advance _ tail => finalNode tail

end PerimeterSpine

inductive NonClosingPosition
    {Explicit : Type uE}
    {Implicit : Type uI}
    {Compatible : Implicit → Explicit → Type uK}
    {Difference : Type uD}
    {Provenance : Difference → Type uP} :
    {node : LocalNode Explicit Implicit Compatible Difference Provenance} →
    PerimeterSpine Compatible node → Type _
  | here
      {node nextNode :
        LocalNode Explicit Implicit Compatible Difference Provenance}
      {nextCompatible : Compatible node.implicit nextNode.explicit}
      {tail : PerimeterSpine Compatible nextNode} :
      NonClosingPosition (.advance nextCompatible tail)
  | later
      {node nextNode :
        LocalNode Explicit Implicit Compatible Difference Provenance}
      {nextCompatible : Compatible node.implicit nextNode.explicit}
      {tail : PerimeterSpine Compatible nextNode} :
      NonClosingPosition tail →
      NonClosingPosition (.advance nextCompatible tail)

/- Structural precedence between non-closing positions.  The relation carries
   only order information: no rank, distance, contiguity, or realization data
   is encoded here. -/
inductive NonClosingPrecedes
    {Explicit : Type uE}
    {Implicit : Type uI}
    {Compatible : Implicit → Explicit → Type uK}
    {Difference : Type uD}
    {Provenance : Difference → Type uP} :
    {node : LocalNode Explicit Implicit Compatible Difference Provenance} →
    (remaining : PerimeterSpine Compatible node) →
    NonClosingPosition remaining →
    NonClosingPosition remaining →
    Prop
  | here_later
      {node nextNode :
        LocalNode Explicit Implicit Compatible Difference Provenance}
      {nextCompatible : Compatible node.implicit nextNode.explicit}
      {tail : PerimeterSpine Compatible nextNode}
      (position : NonClosingPosition tail) :
      NonClosingPrecedes
        (.advance nextCompatible tail)
        .here
        (.later position)
  | later_later
      {node nextNode :
        LocalNode Explicit Implicit Compatible Difference Provenance}
      {nextCompatible : Compatible node.implicit nextNode.explicit}
      {tail : PerimeterSpine Compatible nextNode}
      {first second : NonClosingPosition tail} :
      NonClosingPrecedes tail first second →
      NonClosingPrecedes
        (.advance nextCompatible tail)
        (.later first)
        (.later second)


/- Immediate structural adjacency between non-closing positions.  Unlike
   `NonClosingPrecedes`, this relation is not transitive: it records exactly
   one canonical successor step in the perimeter spine. -/
inductive NonClosingNext
    {Explicit : Type uE}
    {Implicit : Type uI}
    {Compatible : Implicit → Explicit → Type uK}
    {Difference : Type uD}
    {Provenance : Difference → Type uP} :
    {node : LocalNode Explicit Implicit Compatible Difference Provenance} →
    (remaining : PerimeterSpine Compatible node) →
    NonClosingPosition remaining →
    NonClosingPosition remaining →
    Prop
  | here_next
      {node nextNode thirdNode :
        LocalNode Explicit Implicit Compatible Difference Provenance}
      {firstCompatible : Compatible node.implicit nextNode.explicit}
      {secondCompatible : Compatible nextNode.implicit thirdNode.explicit}
      {tail : PerimeterSpine Compatible thirdNode} :
      NonClosingNext
        (.advance firstCompatible (.advance secondCompatible tail))
        .here
        (.later .here)
  | later_next
      {node nextNode :
        LocalNode Explicit Implicit Compatible Difference Provenance}
      {nextCompatible : Compatible node.implicit nextNode.explicit}
      {tail : PerimeterSpine Compatible nextNode}
      {first second : NonClosingPosition tail} :
      NonClosingNext tail first second →
      NonClosingNext
        (.advance nextCompatible tail)
        (.later first)
        (.later second)

namespace NonClosingPrecedes

theorem ne
    {Explicit : Type uE}
    {Implicit : Type uI}
    {Compatible : Implicit → Explicit → Type uK}
    {Difference : Type uD}
    {Provenance : Difference → Type uP}
    {node : LocalNode Explicit Implicit Compatible Difference Provenance}
    {remaining : PerimeterSpine Compatible node}
    {first second : NonClosingPosition remaining}
    (precedes : NonClosingPrecedes remaining first second) : first ≠ second := by
  induction precedes with
  | here_later _ =>
      intro equality
      cases equality
  | later_later _ inductionHypothesis =>
      intro equality
      exact inductionHypothesis (NonClosingPosition.later.inj equality)

end NonClosingPrecedes

namespace NonClosingNext

theorem toPrecedes
    {Explicit : Type uE}
    {Implicit : Type uI}
    {Compatible : Implicit → Explicit → Type uK}
    {Difference : Type uD}
    {Provenance : Difference → Type uP}
    {node : LocalNode Explicit Implicit Compatible Difference Provenance}
    {remaining : PerimeterSpine Compatible node}
    {first second : NonClosingPosition remaining}
    (next : NonClosingNext remaining first second) :
    NonClosingPrecedes remaining first second := by
  induction next with
  | here_next => exact .here_later .here
  | later_next _ inductionHypothesis =>
      exact .later_later inductionHypothesis

end NonClosingNext


structure CircularPresentation where
  Explicit : Type uE
  Implicit : Type uI
  Compatible : Implicit → Explicit → Type uK
  Difference : Type uD
  Provenance : Difference → Type uP
  initialNode :
    LocalNode Explicit Implicit Compatible Difference Provenance
  perimeter : PerimeterSpine Compatible initialNode
  perimeterPositive : NonClosingPosition perimeter
  finalJunction :
    Compatible perimeter.finalNode.implicit initialNode.explicit
  Endpoint : Type uEnd
  leftEndpoint : Endpoint
  rightEndpoint : Endpoint
  leftPole : Difference → Endpoint
  rightPole : Difference → Endpoint
  initialLeftPole :
    leftPole initialNode.difference = leftEndpoint
  initialRightPole :
    rightPole initialNode.difference = rightEndpoint
  TotalLoop : Type uLoop
  closeFromIdentification : leftEndpoint = rightEndpoint → TotalLoop
  loopContractsInitialDifference :
    TotalLoop →
      leftPole initialNode.difference = rightPole initialNode.difference
  rejectInitialContraction :
    (provenance : Provenance initialNode.difference) →
    leftPole initialNode.difference = rightPole initialNode.difference → False

namespace CircularPresentation

def rejectTotalLoop (P : CircularPresentation) : P.TotalLoop → False :=
  fun loop =>
    P.rejectInitialContraction
      P.initialNode.provenance
      (P.loopContractsInitialDifference loop)

def endpointsSeparated (P : CircularPresentation) :
    P.leftEndpoint ≠ P.rightEndpoint :=
  fun equality => P.rejectTotalLoop (P.closeFromIdentification equality)

end CircularPresentation
def FinalJunctionCompatibility (P : CircularPresentation) : Type _ :=
  P.Compatible
    P.perimeter.finalNode.implicit
    P.initialNode.explicit

/- This witness separates raw closing compatibility from contraction: a
   junction may be positively present while the two endpoints remain apart. -/
structure RawJunctionWithSeparatedEndpoints
    (P : CircularPresentation) where
  junction : FinalJunctionCompatibility P
  separated : P.leftEndpoint ≠ P.rightEndpoint

namespace CircularPresentation

/-- The terminal junction is positively present while the endpoint
identification remains rejected by the closure interface. -/
def junctionWithSeparatedEndpoints
    (P : CircularPresentation) :
    RawJunctionWithSeparatedEndpoints P :=
  { junction := P.finalJunction
    separated := P.endpointsSeparated }

/-- Terminal compatibility cannot uniformly be consumed as endpoint
identification inside the same circular presentation. -/
def rejectFinalJunctionAsIdentification
    (P : CircularPresentation)
    (identify :
      FinalJunctionCompatibility P →
        P.leftEndpoint = P.rightEndpoint) : False :=
  P.endpointsSeparated (identify P.finalJunction)

end CircularPresentation

end StrongPerimetralTurning

/- AXIOM_AUDIT_BEGIN -/
#print axioms StrongPerimetralTurning.LocalNode
#print axioms StrongPerimetralTurning.PerimeterSpine
#print axioms StrongPerimetralTurning.PerimeterSpine.startNode
#print axioms StrongPerimetralTurning.PerimeterSpine.finalNode
#print axioms StrongPerimetralTurning.NonClosingPosition
#print axioms StrongPerimetralTurning.NonClosingPrecedes
#print axioms StrongPerimetralTurning.NonClosingNext
#print axioms StrongPerimetralTurning.NonClosingPrecedes.ne
#print axioms StrongPerimetralTurning.NonClosingNext.toPrecedes
#print axioms StrongPerimetralTurning.CircularPresentation
#print axioms StrongPerimetralTurning.CircularPresentation.rejectTotalLoop
#print axioms StrongPerimetralTurning.CircularPresentation.endpointsSeparated
#print axioms StrongPerimetralTurning.FinalJunctionCompatibility
#print axioms StrongPerimetralTurning.RawJunctionWithSeparatedEndpoints
#print axioms StrongPerimetralTurning.CircularPresentation.junctionWithSeparatedEndpoints
#print axioms StrongPerimetralTurning.CircularPresentation.rejectFinalJunctionAsIdentification
/- AXIOM_AUDIT_END -/
