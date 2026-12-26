# Share

[Français](#les-bases-pour-comprendre) · [English](#the-essentials)

## Les bases pour comprendre

*Préalable. Usuellement, on utilise des fondements dyadiques. Ici, ils sont triadiques. L’exécution ne suppose pas la prédictibilité ni aucune clôture finie a priori.*

### Une architecture formelle stratifiée articulant trois pôles irréductibles

- **Syntaxe et exécution explicite** (grammaires libres, dérivations et transitions sans quotients de type ni règles de réflexion d’égalité).
- **Identité et admissibilité** (hors syntaxe, transports réversibles, persistance dirigée, congruences et bisimulations preuve-pertinentes, contrats de continuation et familles de contrats avec témoins d’autorisation `Allow`, et sémantique relative de modèles).
- **Certification, spécialisée par strate** (attestant aussi bien les correspondances entre exécution, dérivation et sémantique que les obstructions, séparations et non-factorisations).

### Grouping (comment la convergence fonctionne sans quotients)

Le grouping remplace les quotients oublieux par une convergence opérationnelle auditable. Plusieurs origines convergent vers une cible commune ou une forme normale, tout en conservant intactes leurs origines et intacts leurs témoins de production.

Parce que le grouping ne décide jamais de l’identité par lui-même, toute convergence reste auditable devant n’importe quel contrat applicable par la certification. La cible commune est validée comme mémoire commune lorsque la projection vers cette cible constitue une réalisation exacte du contrat considéré. Toute séparation positivement certifiée par ce contrat fournit une preuve constructive de non-factorisation par la seule cible commune.

En mots simples, la certification sert l’interdépendance.

La capacité expressive est maximisée. Aucune compression entre pôles, aucun recouvrement, aucune « confusion ».

---

## The essentials

*Preliminary note. Foundations are usually dyadic. Here, they are triadic. Execution presupposes neither predictability nor any a priori finite closure.*

### A stratified formal architecture articulating three irreducible poles

- **Syntax and explicit execution** (free grammars, derivations and transitions without quotient types or equality reflection rules).
- **Identity and admissibility** (outside syntax, reversible transports, directed persistence, proof-relevant congruences and bisimulations, continuation contracts and families of contracts with `Allow` authorization witnesses, and semantics relative to models).
- **Certification, specialized for each stratum** (attesting both to correspondences among execution, derivation and semantics and to obstructions, separations and non-factorizations).

### Grouping (how convergence works without quotients)

Grouping replaces quotients that discard information with auditable operational convergence. Multiple origins converge on a common target or normal form. Each origin and its production witnesses remain intact.

Because grouping never determines identity on its own, certification can audit any convergence against any applicable contract. The common target is validated as shared memory when the projection onto that target constitutes an exact realization of the contract in question. Any separation positively certified by that contract provides a constructive proof that factorization through the common target alone is impossible.

In simple terms, certification serves the interdependence of the three poles.

Expressive power is maximized. No compression across poles, no overlap, no “confusion”.
