import Init

/-!
# Constructive contractibility over `Sort`

The carrier may be proposition-valued or data-valued. A contractible carrier
is supplied by a positive center together with a contraction of every element
to that center.
-/

universe uCarrier

structure ContractibleSort (Carrier : Sort uCarrier) where
  center : Carrier
  contracts : (value : Carrier) -> value = center

/- AXIOM_AUDIT_BEGIN -/
#print axioms ContractibleSort
/- AXIOM_AUDIT_END -/
