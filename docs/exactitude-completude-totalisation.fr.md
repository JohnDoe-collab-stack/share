# Exactitude, complétude, totalisation et obstructions bilatérales de production

[Accueil](../README.fr.md) · [English version](exactness-completeness-totalization.en.md)

## Introduction

Deux exécutions autorisées aboutissent à la même cible opérationnelle.
Peut-on utiliser cette cible comme mémoire commune sans perdre ce que le
contrat exige de lire ? Dans l’instance de Gödel, la réponse tient à la
différence entre **produire une phrase vraie** et **produire une preuve de
cette phrase dans la théorie qui l’a engendrée**.

Cette question se pose à trois échelles, celle du
[grouping et de la séparation des terminaux](#grouping-et-séparation-des-terminaux),
celle de la [progression des théories](#progression-des-théories) et celle
de la [mémoire exacte de la progression](#mémoire-exacte-de-la-progression).
La théorie de la formation précise d’abord quelles conversions chacune de
ces constructions peut utiliser.

Une correspondance exacte peut être réciproque sans que les deux directions
de sa constitution possèdent la même origine. De même, une totalisation peut
permettre de relire la correspondance qu'elle exécute sans devenir pour autant
la source de cette correspondance. L'équivalence des contenus ne détermine
donc pas leur ordre de formation.

Nous formalisons cette distinction au moyen d'une grammaire positive dans
laquelle la correspondance exacte est constituée en amont et la totalisation
reçoit cette correspondance comme prémisse. Pour tout arbre de totalisation
engendré par cette grammaire et toute `ExactFormationRepresentation`
satisfaisant `formExact`, la totalisation interprétée est exactement
`CompleteRelationalTotalization.ofCorrespondence` appliquée à la
correspondance calculée par `formationSource`. Cette loi globale est démontrée
par induction sur les formations ; elle n'est pas reçue comme un champ de la
représentation. Elle demeure vraie lorsque les types porteurs changent. La
lecture inverse récupère le contenu relationnel d'un objet déjà formé ; elle ne
produit aucune arête de formation inverse.

Les régimes complet et incomplet fournissent deux réalisations opposées de
cette même structure. Dans le régime complet, la correction et la complétude
constituent les deux directions de la correspondance, puis rendent possible la
totalisation. Dans le régime incomplet, l’exécution gödelienne fournit la
vérité de G et sa non-prouvabilité. Le contrat de négation exacte permet
ensuite de certifier la non-prouvabilité de sa négation. Toute fonction qui
prétend produire la preuve opposée depuis l'une de ces obstructions calcule
positivement `Empty`.

Le résultat ne consiste donc pas à renforcer séparément la complétude ou
l'incomplétude. Il établit leur articulation au sein d'une même théorie de
formation :

> **L'exactitude réciproque des contenus n'abolit pas l'ordre de leur
> constitution. Cet ordre est positivement formé, conservé par toute
> représentation exacte de la grammaire et manifesté soit par la réussite
> d'une totalisation, soit par l'obstruction constructive de la direction
> productive requise.**

## Distinctions fondamentales

Il faut distinguer la correction, la complétude, l’exactitude et la
totalisation.

Pour une théorie classique du premier ordre T et une phrase φ, la correction
affirme :

> T ⊢₍CL₎ φ → T ⊨ₜ φ

La complétude affirme la réciproque :

> T ⊨ₜ φ → T ⊢₍CL₎ φ

Lorsque les deux coexistent :

> T ⊢₍CL₎ φ ↔ T ⊨ₜ φ

C’est le théorème de complétude de Gödel pour la logique classique du premier
ordre, accompagné de sa correction. La dérivabilité et la conséquence de
Tarski restent deux pôles distincts, reliés exactement dans les deux
directions.

Il faut également distinguer :

- T ⊨ₜ φ : φ est vraie dans tous les modèles de T ;
- ℕ ⊨ φ : φ est vraie dans le modèle standard des naturels.

La complétude classique porte sur le premier régime. Dans l’instance
arithmétique étudiée ici, la vérité de G s’entend au second sens.

### Les trois pôles dans la construction de G

Les [fondations de Share](../fondation.md) permettent de suivre trois
responsabilités dans une même construction.

| Pôle architectural | Ce que l’on suit dans l’instance |
| --- | --- |
| Syntaxe et exécution explicite | La diagonalisation et l’auto-application produisent G. L’histoire conserve les étapes exécutées. |
| Identité et admissibilité | L’interprétation fixe le sens de la vérité. Le contrat précise les actions autorisées, les témoins `Allow` et les lectures à préserver. |
| Certification par strate | Le point fixe relie la phrase produite à son énoncé de non-prouvabilité. La certification opérationnelle établit ensuite quelles distinctions toute mémoire exacte doit conserver. |

Dans [la construction du témoin](../ConstitutiveCircularity/Instances/Godel/Diagonal.lean#L219-L242),
`certifyExecutedGodelWitness` reçoit la production, établit le point fixe,
en déduit la non-prouvabilité en utilisant la correction, puis utilise cette
non-prouvabilité pour construire le témoin de vérité. Les deux résultats
portent sur la phrase de la production reçue. Le
[système effectif de l’arithmétique de Heyting](../ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/Godel.lean#L481-L511)
fournit les opérations de codage, les vérificateurs et l’interprétation.

Le mot *pôle* désigne aussi, localement, les deux extrémités d’une
correspondance. Ainsi, `Truth(G)` et `Proof(G)` sont les deux lectures
étudiées. Les trois rôles historiques de production, de certification et de
continuation spécifient quant à eux des exigences que des occurrences
doivent réaliser. La distinction deux à deux porte sur les occurrences
de cette histoire précise.

### Portée du rapprochement avec Gödel

Le [premier théorème d’incomplétude](https://plato.stanford.edu/entries/goedel-incompleteness/)
porte sur la possibilité de démontrer ou de réfuter une phrase dans un
système fixé. La preuve originale de 1931 utilise l’ω-cohérence pour
exclure la preuve de la négation. Ici, l’instance utilise la correction
dans le modèle standard et la négation exacte. Les résultats sur les
mémoires demandent en plus quelles représentations préservent les
observations d’un contrat donné. Leur portée dépend donc de ce contrat.

## Thèse centrale et contribution

La contribution n’est pas un nouveau théorème d’incomplétude pris isolément.
Elle établit, dans un même dispositif formel, que l’exactitude, la complétude
productive et la totalisation sont trois niveaux distincts ; elle construit
leur articulation dans les régimes complet et incomplet, puis démontre que leur
ordre constitutif ne disparaît ni par conversion inverse ni par changement de
représentation exacte.

Le résultat central possède une forme d'impossibilité précise :

> **Théorème d'impossibilité.** Toute représentation exacte de la grammaire
> factorise par la correspondance constituée en amont. Aucune représentation
> exacte ne peut former une totalisation indépendamment de cette
> correspondance, et le changement de porteurs ne modifie pas cette nécessité.

Nous appelons cette dépendance nécessaire, productive et conservée sous
représentation exacte une **causalité constitutive de formation**.

Le champ local `formExact` exige seulement que l'interprétation commute avec
chaque formateur. La factorisation globale de tout arbre engendré n'est pas un
champ reçu : elle est démontrée par induction, puis spécialisée aux arbres de
totalisation par
`every_exact_representation_factors_through_correspondence`.

Dans le cas incomplet, le `False` terminal n'est jamais reçu comme fondement
de la construction. La voie affirmative produit d'abord une décision positive,
le certificat construit ensuite `Empty` en consommant la branche produite, et
`Empty.elim` fournit seulement la lecture propositionnelle terminale dans
`False`.

La complétude productive désigne ici la disponibilité effective de la
conversion qui construit le témoin manquant depuis le pôle reçu. Elle ne se
confond ni avec le seul énoncé d’une relation exacte, ni avec l’opération de
totalisation qui consomme cette conversion.

Ces trois niveaux sont distingués par leur rôle, sans être artificiellement
séparés en trois données indépendantes. La complétude productive est le champ
dirigé `complete` ; la correspondance exacte le réunit à la correction pour
tout jugement ; la totalisation est l’opération aval qui consomme ces deux
directions déjà constituées.

## Le changement fondationnel : le global n’est pas le total

Le caractère global qualifie la portée de la correspondance : ses champs
`sound` et `complete` sont quantifiés sur tout jugement du régime.
Le caractère total qualifie une opération :
depuis l’un des pôles effectivement reçu,
`totalizeAt` produit la clôture qui conserve ce pôle et construit l’autre. Le
global et le total ne désignent donc pas la même propriété.

Dans le régime complet, la correspondance globalement exacte contient déjà
la ressource productive qui rend la totalisation calculable. Cette
convertibilité des contenus n’inverse pas leur ordre de justification :
`globalExactnessBeforeTotalization` construit dans `Type` un certificat qui
retient l’occurrence antérieure de la correspondance, exclut une prémisse
inverse de totalisation et impose la même factorisation dans toute
représentation exacte de la grammaire positive déclarée qui satisfait
`formExact`, même lorsque ses porteurs changent.

Le sens inverse est un readback aval.
`toCorrespondence` récupère le contenu relationnel d’une totalisation déjà formée ;
il ne transforme pas cette
récupération en source de la formation qui la justifie. Dans le régime
incomplet, les déterminations positives et leurs obstructions restent
constituées, tandis que la direction productive requise pour la totalisation
est rejetée.

## Théorème d'impossibilité sous représentation exacte

La convertibilité constructive entre correspondance et totalisation concerne
leurs contenus. L'antériorité fondationnelle concerne leur formation et leur
justification. Le module `CompletenessTotalization.FoundationalPriority`
établit cette seconde relation par une grammaire strictement positive :

- le formateur `constitute` ne reçoit aucune prémisse et produit une
  correspondance exacte positivement fournie ;
- le formateur `totalize` reçoit exactement une formation de correspondance et
  produit une formation de totalisation ;
- `correspondencePriorityReceipt` conserve l'histoire exacte de cette prémisse
  et distingue sa référence de l'occurrence fraîche de la totalisation ;
- `noTotalizationPremiseOfCorrespondence` établit constructivement l'absence
  d'une prémisse de totalisation dans la formation d'une correspondance ;
- `formationSource` calcule, depuis toute formation admissible, la
  correspondance qui la justifie ;
- `project_factors_through_source` prouve que la projection sémantique de toute
  formation de totalisation passe par cette source ;
- `every_exact_representation_factors_through_correspondence` étend cette
  factorisation à toute représentation, même munie de porteurs différents,
  dont l'interprétation respecte les équations de ses formateurs.

Le champ local `formExact` exprime la dernière obligation sur chaque formateur.
La loi globale n'est pas reçue dans la représentation :
`representation_project_exact` la démontre pour tout arbre engendré par
induction sur la grammaire.

Plus précisément, pour toute `ExactFormationRepresentation` et tout arbre
engendré de sort `.totalization`, la totalisation obtenue après projection
dans la représentation puis interprétation est exactement
`CompleteRelationalTotalization.ofCorrespondence` appliquée à la
correspondance calculée par `formationSource`. Il n'existe donc aucune
représentation exacte et aucun arbre de totalisation engendré dont
l'interprétation échappe à cette source. Cette impossibilité subsiste lorsque
les types porteurs de la représentation changent.

Le sens inverse est également caractérisé. `readback` reçoit une totalisation
déjà formée et extrait les conversions qu'elle exécute. Les lois
`readback_sound_is_totalization_output` et
`readback_complete_is_totalization_output` identifient ces conversions aux
sorties de cette totalisation reçue. Cette lecture révèle la correspondance
nécessairement incarnée par l'objet aval ; elle ne constitue pas une formation
de correspondance à partir d'une prémisse de totalisation.

Le critère ne dépend donc pas du choix d'un constructeur de valeurs. Il est
invariant pour toutes les représentations exactes de la grammaire de formation
déclarée : leur interprétation de la totalisation est uniquement déterminée
par la correspondance retenue en amont.

### Causalité constitutive de formation

Une formation A est une cause constitutive d'une formation B lorsque A est une
prémisse typée requise et effectivement consommée pour former B, que son
occurrence demeure distincte de l'occurrence produite, qu'aucune formation
inverse ne remplace cette dépendance et que toute représentation exacte
satisfaisant `formExact` conserve la factorisation de B par A.

`globalExactnessBeforeTotalization` construit exactement ce certificat :
`correspondencePriorityReceipt` conserve la prémisse reçue,
`correspondenceReference_ne_totalizationFresh` distingue les deux occurrences,
`noTotalizationPremiseOfCorrespondence` exclut la formation inverse,
`canonicalTotalization` atteste la consommation de la source et
`representationFactorization` conserve cette dépendance sous toute
représentation exacte. La correspondance exacte est donc une cause
constitutive de la totalisation relativement à la grammaire positive déclarée.

## Cas de la complétude

Une correspondance exacte contient déjà les deux directions :

> Derivable(φ) → Holds(φ)

> Holds(φ) → Derivable(φ)

Une totalisation relationnelle peut alors recevoir l’un des pôles et produire
une paire qui conserve ce pôle tout en construisant l’autre. Elle ne fusionne
pas les prédicats et ne crée aucune des deux directions.

> **La complétude est la condition de réussite de la totalisation
> relationnelle, et non son produit.**

L’ordre constitutif est :

> régime sémantique
> → correction et complétude
> → correspondance exacte
> → totalisation relationnelle

Cet ordre est réalisé par les termes Lean.
`FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderSoundness`
et
`FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderCompleteness`
sont réunis dans
`FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderExact`,
puis dans
`FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderExactCorrespondence`.
Cette correspondance est l’unique champ de
`FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderConstitutedTotalization`.
Ensuite seulement, sa projection calculée `asTotalization` fournit
`FirstOrderCompleteness.ExternalClassical.FoundationBoundary.foundationFirstOrderRelationalTotalization`,
réexportée par
`FirstOrderCompleteness.ExternalClassical.FoundationBoundary.firstOrderRelationalTotalization`.
Le type conserve donc la provenance de la totalisation : la correspondance
exacte est reçue avant que la totalisation soit calculée.

La cible formelle classique est atteinte pour toute signature, toute théorie
et toute phrase du calcul de premier ordre épinglé :

> `FoundationProvable T φ ↔ FoundationTarskiConsequence T φ`

Ici, `FoundationProvable T φ` est précisément
`Nonempty (FoundationDerivation T φ)`. Ce niveau propositionnel ne doit pas
être confondu avec le niveau positif qui produit directement une valeur de
type `FoundationDerivation T φ`. La fonction
`externalFirstOrderCompletenessWitness` réalise cette extraction positive par
`Classical.choice`. Elle est donc explicitement `noncomputable` et demeure
confinée à la frontière classique externe.

`FoundationTarskiConsequence T φ` est la conséquence de Tarski de Foundation :
elle quantifie sur les `SmallStruc L`, c’est-à-dire les structures de premier
ordre de petit univers dont le domaine porte un témoin `Nonempty`. La preuve
consomme le théorème général `FFL.FirstOrder.Theory.Proof.complete_iff`; elle ne
reçoit aucune hypothèse de complétude.

Ce résultat Foundation est distinct de
`FirstOrderCompleteness.ExternalClassical.firstOrderSoundness`, qui établit la
correction règle par règle du calcul autonome local. La correction, la
complétude et l’exactitude Foundation appartiennent au namespace séparé
`FirstOrderCompleteness.ExternalClassical.FoundationBoundary`. Aucun pont ne
les identifie au calcul autonome.

## Cas de l’incomplétude — constitution initiale

L’instance gödelienne existante du projet produit une phrase G, un témoin de
vérité et un rejet de toute preuve de G :

> Truth(G)

> Proof(G) → Empty

Elle rejette donc directement la conversion locale :

> (Truth(G) → Proof(G)) → Empty

La déclaration existante
`ExecutedGodelWitness.rejectProducedCompleteness` réalise déjà ce chemin
initial.

À partir du même `ExecutedGodelWitness`, `PerimetralCorrespondence` et
`Undecidability` forment deux branches indépendantes du graphe d'imports. La
première constitue les rôles et les admissions périmétrales ; la seconde
constitue le certificat bilatéral. Leur première jonction est
`AffirmativeUndecidability`.

## Rôles constitutifs de l'instance de Gödel

Un rôle constitutif est une exigence typée désignant une place relationnelle
qu'une occurrence doit réaliser. Il n'est ni cette occurrence, ni la ressource
portée par son nœud, ni une valeur lue, ni une obstruction.

Pour la présentation périmétrale de l'exécution de Gödel, le type des rôles
internes est `NonClosingPosition P.perimeter`. Il contient exactement les deux
positions constituées par les deux avancées de la spine :

- le rôle interne de production,
  `godelProductionPosition execution.witness = .here` ;
- le rôle interne de certification,
  `godelCertificationPosition execution.witness = .later .here`.

La famille complète des exigences circulaires est
`CircularRequirement P`, c'est-à-dire la somme des rôles internes et du rôle
final `FinalRequirement P`. Ce dernier est contractible et possède l'unique
exigence `FinalRequirement.distinguished`. Dans l'instance de Gödel, la
nouvelle occurrence produite après le périmètre réalise exactement ce rôle
final de continuation.

`GodelAffirmativeConstitution` conserve les trois occurrences réalisatrices :
`productionOccurrence`, `certificationOccurrence` et
`continuationOccurrence`. Les deux premières sont les occurrences anciennes
des deux rôles internes ; la troisième est la nouvelle occurrence de
l'extension. Les champs `productionCertificationDistinct`,
`productionContinuationDistinct` et `certificationContinuationDistinct`
établissent qu'elles sont deux à deux distinctes.

Les catégories restent ainsi séparées dans les types :

- les rôles sont les positions de production et de certification, puis
  l'exigence finale de continuation ;
- `produced`, `certified` et `continued` sont les ressources portées par les
  nœuds ;
- `Truth(G)` et `Proof(G)` sont les deux pôles ;
- les fonctions vers `Empty` sont des obstructions ;
- `GodelAdmissionRoute.explicit` et `GodelAdmissionRoute.implicit` sont des
  indices de provenance des voies d'admission.

La construction ne se contente donc pas d'énumérer trois étapes. Elle établit
la réalisation exacte des exigences relationnelles par des occurrences
historiques distinctes, puis conserve cette distinction jusqu'aux lectures
aval.

## Extension bilatérale du cas incomplet

La formalisation aval construit désormais la négation exacte `¬G` de la même
phrase exécutée `G`. Sa sémantique est conservée dans les deux directions :

> Truth(¬G) → Truth(G) → Empty

> (Truth(G) → Empty) → Truth(¬G)

Le témoin exécuté et ce contrat de négation construisent ensemble :

> Truth(G)

> Proof(G) → Empty

> Proof(¬G) → Empty

La seconde non-prouvabilité consomme une preuve supposée de `¬G`, la transporte
vers `Truth(¬G)` par `haProofSound`, puis la confronte au même
`trueWitness : Truth(G)`. Les deux rejets portent donc sur les deux branches de
la même phrase effectivement produite.

La décision positive est une donnée dans `Type` :

> Decision(G) := Proof(G) ⊕ Proof(¬G)

Le certificat bilatéral analyse la branche reçue et construit :

> Decision(G) → Empty

> Decision(G) → False

La complétude syntaxique positive quantifie sur toutes les phrases :

> (s : Sentence) → Proof(s) ⊕ Proof(¬s)

Elle est rejetée en l’évaluant sur la phrase exécutée `G`. Sa formulation
propositionnelle
`∀ s, Nonempty (Proof(s)) ∨ Nonempty (Proof(¬s))` est rejetée séparément au
même point.

Enfin, les projections explicite et implicite d’une même admission positive
produisent chacune une décision par leur producteur propre :

> admission positive
> → Proof(G)
> → Decision(G)
> → Empty
> → False

Les sorties explicite et implicite habitent des types indexés distincts par
`GodelAdmissionRoute`. Le paquet final conserve les deux producteurs. L’indice
est effacé par `toDecision` seulement lorsque le certificat commun consomme la
décision. Le contrôle de dépendances vérifie dans chaque corps le producteur
amont effectivement utilisé, l’admission reçue et le témoin de vérité projeté
depuis l’exécution reçue.

L’ordre constitutif étendu est donc :

> phrase et témoin exécutés
> → négation exacte
> → certificat bilatéral de non-prouvabilité
> → rejet de la décision
> → rejet de la complétude syntaxique
> → rejet des admissions explicite et implicite

Les modules autonomes qui réalisent cette extension et leurs résultats sont
audités sans axiome :

- `ConstitutiveCircularity/Instances/Godel/Undecidability.lean` ;
- `ConstitutiveCircularity/Instances/Godel/AffirmativeUndecidability.lean` ;
- `ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/Negation.lean` ;
- `ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/Undecidability.lean` ;
- `ConstitutiveCircularity/Instances/Godel/Bilateral.lean`.

Le résultat incomplet est ainsi bilatéral : la vérité de `G` est positivement
constituée, et aucune des deux branches internes de décision ne peut produire
une preuve de la phrase exécutée ou de sa négation exacte. La constitution des
deux obstructions précède le rejet de toute totalisation qui prétendrait
fournir cette décision.

## Correspondance, production et décision

Trois opérations doivent rester distinctes. Une correspondance exacte fournit,
pour toute phrase, les deux conversions entre dérivabilité et validité. Une
production reçoit un témoin déterminé et calcule son correspondant dans
l’autre pôle. Une décision doit choisir une branche de preuve sans recevoir au
préalable le témoin qui la détermine. La première structure peut donc être
globale et réciproque sans que la troisième soit disponible.

### Rejets périmétraux explicite et implicite

Dans la branche périmétrale, les déclarations existantes
`rejectGodelExplicitSameRegimeAdmission` et
`rejectGodelImplicitSameRegimeAdmission` réalisent déjà les rejets explicite
et implicite d'une admission dans le même régime.

Chacune construit d'abord `Empty` par
`rejectGodelExplicitAdmissionToEmpty` ou
`rejectGodelImplicitAdmissionToEmpty`, puis obtient son `False` terminal par
`Empty.elim`.

### Obstructions bilatérales de production

Dans le cas complet, la complétude joue un rôle positif : correction et
complétude constituent d’abord les deux conversions, puis la totalisation
relationnelle les consomme. À la frontière Foundation, `Classical.choice`
extrait une dérivation d’un type dont `Nonempty` garantit déjà l’habitation.
Cette extraction n’est pas assimilable à la production d’un élément d’un type
dont chaque habitant est transformé en `Empty`.

Dans le cas incomplet, le témoin exécuté établit déjà l’obstruction locale :

```text
(Truth(G) → Proof(G)) → Empty
```

Le certificat bilatéral établit maintenant deux obstructions de production
supplémentaires :

```text
((Proof(G) → Empty) → Proof(¬G)) → Empty
((Proof(¬G) → Empty) → Proof(G)) → Empty
```

La première consomme le producteur supposé avec `sentenceUnprovable`, puis
remet la preuve de `¬G` obtenue à `negatedSentenceUnprovable`. La seconde
consomme le producteur supposé avec `negatedSentenceUnprovable`, puis remet la
preuve de `G` obtenue à `sentenceUnprovable`. Les deux chemins sont réalisés
respectivement par :

- `ExecutedGodelUndecidabilityCertificate.rejectNegatedSentenceProofFromSentenceUnprovabilityToEmpty` ;
- `ExecutedGodelUndecidabilityCertificate.rejectSentenceProofFromNegatedSentenceUnprovabilityToEmpty`.

Leurs théorèmes terminaux vers `False` sont :

- `ExecutedGodelUndecidabilityCertificate.rejectNegatedSentenceProofFromSentenceUnprovability` ;
- `ExecutedGodelUndecidabilityCertificate.rejectSentenceProofFromNegatedSentenceUnprovability`.

### Le `False` terminal procède de l'affirmatif

Pour chacune des deux voies d'admission,
`godelExplicitAdmissionToDecision` ou `godelImplicitAdmissionToDecision`
reçoit une admission positive du même régime. La voie correspondante extrait
un noyau de contraction, en déduit la production
`Truth(G) → Proof(G)`, l'applique au témoin `trueWitness` déjà constitué et
forme la branche positive `.inl` de `ExecutedGodelDecision`.

`rejectDecisionToEmpty` consomme alors cette décision. Sur la branche `.inl`,
son corps remet directement la preuve produite à
`sentenceUnprovable : Proof(G) → Empty`. Le résultat de ce calcul est
`Empty`. Les théorèmes terminaux n'ajoutent aucune nouvelle obstruction : leur
corps est exactement `Empty.elim` appliqué à cet `Empty` déjà produit.

Le chemin effectif est donc :

```text
admission positive
→ contraction explicite ou implicite
→ production Truth(G) → Proof(G)
→ application à trueWitness
→ décision positive .inl Proof(G)
→ sentenceUnprovable
→ Empty
→ Empty.elim
→ False
```

Le `False` terminal procède ainsi entièrement de la voie affirmative reçue et
des déterminations déjà constituées. Il n'est ni une prémisse, ni une
contradiction importée, ni la source de l'obstruction : il est la lecture
propositionnelle aval de l'obstruction positive `Empty`. La réalisation des
rôles fixe le contexte structurel de cette voie ; le corps terminal consomme
précisément l'admission, le producteur de preuve, le témoin de vérité et la
non-prouvabilité, sans reconstruire indépendamment leurs sorties.

La sémantique demeure asymétrique : le témoin positif porte sur `Truth(G)`, et
aucun témoin de `Truth(¬G)` n’est produit. L’intérieur syntaxique est en
revanche bilatéralement fermé par les deux fonctions `Proof(G) → Empty` et
`Proof(¬G) → Empty`. Cette symétrie des obstructions ne transforme donc pas la
vérité constituée de `G` en une indétermination.

Enfin, les producteurs explicite et implicite d’admission conservent leur
provenance dans leurs types indexés. Leur route n’est volontairement effacée
par `toDecision` qu’au point où le certificat commun consomme la décision. Les
deux nouvelles obstructions prolongent la même discipline : elles consomment
les champs du certificat reçu et ne reconstruisent aucune preuve depuis des
ressources plus anciennes.

## Raccord terminal des régimes complet et incomplet

Le raccord générique `rejectGodelRelationalTotalization` projette les familles
de témoins dans `Prop` par `Nonempty`. Il fournit
`⟨witness.trueWitness⟩` à la totalisation supposée. Le champ `derivable` obtenu
a le type `Nonempty (Proof G)` ; son élimination applique chaque
`proof : Proof G` à `witness.unprovable : Proof G → Empty`, puis élimine
`Empty` vers `False`.

Le module terminal
`ClassicalFirstOrderCompleteness.HeytingArithmeticContrast` instancie ce
chemin avec
`HeytingArithmetic.heytingArithmeticGodelExecution.witness`. La déclaration
`rejectHeytingArithmeticRelationalTotalization` expose le système effectif HA,
`haProofCheck`, `haTruth := PLift sentence.models`, la phrase produite, son
témoin de vérité et sa non-prouvabilité déjà construits. Ces trois derniers
objets sont les projections nommées `heytingArithmeticProducedSentence`,
`heytingArithmeticProducedTruth` et
`heytingArithmeticProducedUnprovability` du témoin historique. Enfin,
`heytingArithmeticConstitutedCompletenessContrast` assemble ce rejet concret
avec `foundationFirstOrderConstitutedTotalization` sans modifier l’instance HA
et sans faire remonter la branche complète dans ses dépendances.

Ce résultat ne réfute pas la complétude classique. Les calculs et les régimes
sémantiques sont différents.

## Grouping et séparation des terminaux

### Ce qui converge

Fixons une exécution gödelienne et sa phrase G. Le
[contrat de clôture](../ConstitutiveCircularity/Instances/Godel/OperationalClosure.lean#L58-L74)
associe à chaque source une lecture qui est elle-même un type. À gauche,
un habitant de `Truth(G)` témoigne de la vérité de G. À droite, un
habitant de `Proof(G)` serait une preuve interne de G. Ces lectures
concernent la même phrase, dans le même régime.

À l’état initial, la profondeur additionnelle vaut zéro et les deux côtés
autorisent la requête `close`. La construction
[`godelOperationalGroupingWithoutRead`](../ConstitutiveCircularity/Instances/Godel/OperationalClosure.lean#L590-L603)
obtient les deux autorisations, exécute les deux pas et conserve leurs
témoins. La projection opérationnelle conserve le côté pendant la phase
active et l’omet en phase terminale. On peut donc comparer les deux
exécutions point par point.

| Donnée | Côté sémantique | Côté syntaxique |
| --- | --- | --- |
| Source | `semanticSource` | `syntacticSource` |
| Trace exécutée | `[close]` | `[close]` |
| Événements | Même suite | Même suite |
| Cible en mémoire réduite | Même cible | Même cible |
| Lecture du terminal avant projection | `Truth(G)` | `Proof(G)` |

La [réalisation opérationnelle](../ConstitutiveCircularity/Instances/Godel/OperationalClosure.lean#L199-L253)
transporte les témoins `Allow` dans les deux sens avec les lois
d’aller-retour. Elle préserve aussi `next` et `event`. Sa lecture réduite
est constante. Rien dans ces lois ne fournit encore `read_exact`.

### Pourquoi la cible commune ne suffit pas

Supposons seulement que la mémoire commune permette de transmettre un
témoin de la lecture gauche vers la lecture droite. C’est la condition
[`DirectedTerminalReadoutPreservation`](../ConstitutiveCircularity/Continuation/ReadoutCorrespondence.lean#L12-L41).
Il suffit d’envoyer le témoin gauche dans la lecture de sa mémoire, de le
transporter le long de l’égalité des mémoires, puis de le ramener vers la
lecture droite. Aucune conversion inverse n’est requise.

On obtiendrait ainsi `Truth(G) → Proof(G)`. L’application à
`trueWitness` produirait une preuve de G que `unprovable` enverrait dans
`Empty`. C’est le calcul de
[`rejectGodelComputedGroupingToEmpty`](../ConstitutiveCircularity/Instances/Godel/OperationalClosure.lean#L617-L636).
L’obstruction porte donc déjà sur ce transport dirigé. La convergence
opérationnelle demeure établie.

On peut en tirer une obligation pour **toute** réalisation exacte du
contrat de clôture. Le [séparateur terminal](../ConstitutiveCircularity/Instances/Godel/OperationalClosure.lean#L643-L705)
consomme les deux exécutions conservées dans le grouping. Après la trace
non vide `[close]`, l’expérience supplémentaire `[]` suffit. Sans exécuter
un seul pas de plus, on lit deux types distincts, car leur égalité
transporterait le témoin de vérité vers une preuve de G.

Ainsi, pour les deux terminaux L et R, la projection opérationnelle
les envoie sur la même cible, tandis que toute projection exacte du contrat
les envoie sur des mémoires distinctes. Si cette dernière se factorisait
par la seule cible commune, elle prendrait la même valeur sur L et R.
C’est la non-factorisation recherchée.

L’[instance en arithmétique de Heyting](../ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/OperationalClosure.lean#L39-L61)
précise la portée du résultat. Même en remplaçant la lecture constante
par une lecture arbitraire, on ne peut pas rendre la projection calculée
exacte. La [réalisation identité](../ConstitutiveCircularity/Instances/Godel/OperationalClosure.lean#L151-L165),
elle, conserve les sources et satisfait le contrat.

### Comment la preuve rejoint le grouping générique

Le [transport des occurrences](../ConstitutiveCircularity/Instances/Godel/OperationalPerimetralBridge.lean#L112-L162)
relie les histoires opérationnelle et périmétrale en conservant l’ordre
production, certification, continuation. Ensuite,
[`executedGroupingOfStored`](../ConstitutiveCircularity/Instances/Godel/PerimetralRuntimeGroupingInstance.lean#L268-L292)
conserve les deux productions dans une même image opérationnelle.
[`contractSemanticsOfStored`](../ConstitutiveCircularity/Instances/Godel/PerimetralRuntimeGroupingInstance.lean#L398-L431)
retrouve, pour chaque production, la trace, les événements et l’exécution
de la branche correspondante. Le
[théorème de séparation](../ConstitutiveCircularity/Instances/Godel/PerimetralRuntimeGroupingInstance.lean#L623-L636)
applique à ces occurrences la [nécessité représentationnelle générique](../ConstitutiveCircularity/Continuation/ProducedGroupingSeparation.lean#L184-L211).

La portée du contrat est décisive. Le [test à lecture constante](../Tests/Godel/GodelOperationalClosureRegression.lean#L9-L49)
construit, pour un autre contrat, une réalisation exacte sur `Unit` et un
grouping exécuté depuis deux origines distinctes. Une cible commune peut
donc suffire lorsque les observations exigées le permettent.

## Progression des théories

Comment poursuivre la construction alors que la conversion de la vérité
en preuve est impossible dans la théorie courante ? Le [contrat local](../ConstitutiveCircularity/Instances/Godel/OperationalClosure.lean#L344-L358)
n’autorise plus aucune requête après `close`. La progression agit à une
autre échelle, en étendant la théorie elle-même.

Fixons un stade initial de type `SoundGodelTheoryStage`. Notons Tₙ la
théorie atteinte après n extensions et Gₙ la phrase produite à ce rang. Le
[pas de progression](../ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/GodelTheoryProgression.lean#L40-L112)
utilise deux données de la même exécution.

1. La phrase Gₙ devient le nouvel axiome de Tₙ₊₁. L’occurrence de cet
   axiome fournit une preuve vérifiée de Gₙ dans Tₙ₊₁.
2. Le témoin de vérité de Gₙ justifie la correction de cette extension.
   L’exécution gödelienne sur la théorie étendue produit alors Gₙ₊₁.

La preuve de Gₙ appartient à la théorie étendue. La non-prouvabilité de Gₙ
dans Tₙ reste intacte. Comme les preuves antérieures se transportent vers
les extensions, tout stade ultérieur prouve Gₙ. Sa propre phrase y est
indémontrable. Cette différence établit que
[deux rangs distincts produisent des phrases distinctes](../ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/GodelTheoryProgressionTransversal.lean#L46-L84).

La construction fournit une trace à toute profondeur finie demandée.
Chaque stade garde le grouping de sa propre exécution. Le théorème
[`executedCommonRuntimeTrace_separatesTerminalStage`](../ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/GodelTheoryProgressionCommonRuntime.lean#L236-L255)
retrouve la séparation au stade atteint à partir des données conservées
dans la trace. On n’a pas à identifier les contrats de deux stades successifs.

## Mémoire exacte de la progression

Une séparation à chaque stade ne suffit pas, à elle seule, à imposer une
infinité d’états à une mémoire unique. Pour poser cette nouvelle question,
Share construit [un seul contrat transversal](../ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/GodelTheoryProgressionTransversal.lean#L417-L477),
`godelExecutedTerminalProgressionContract`. Sa transition prolonge la trace
reçue d’un pas et conserve le côté choisi. Sa lecture associe la phrase
effectivement produite à la lecture du terminal de ce côté.

**Deux distinctions interviennent dans la preuve.** Entre deux rangs, les
phrases diffèrent. À rang égal, le séparateur tiré du grouping conservé
distingue les deux côtés. Ainsi, la
[lecture des positions exécutées est injective](../ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/GodelTheoryProgressionTransversal.lean#L540-L588).
Le rang lui-même ne figure pas dans la lecture.

Pour toute réalisation exacte de ce contrat, `next_exact` relie
l’itération en mémoire réduite à la projection de l’exécution source.
Puis `read_exact` impose que deux mémoires égales donnent la même lecture.
Le [théorème d’injectivité](../ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/GodelTheoryProgressionTransversal.lean#L641-L695)
porte donc sur les mémoires effectivement atteintes.

```text
Nat × ClosurePole → Memory
(rang, côté) ↦ mémoire atteinte après ce nombre de pas depuis ce côté
```

Dès les rangs 0, 1 et 2, une telle réalisation doit distinguer six états.
Pour tous les rangs, même un seul côté fournit une injection des naturels.
Le [théorème d’impossibilité](../ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/GodelTheoryProgressionTransversal.lean#L697-L741)
exclut toute réalisation exacte sur une mémoire munie d’une
[`FiniteMemoryPresentation`](../ConstitutiveCircularity/Continuation/FiniteMemoryPresentation.lean#L10-L21),
avec égalité décidable et liste exhaustive sans doublons. La réalisation
identité fournit en revanche une réalisation exacte sur les sources.

La conclusion concerne ce contrat et l’ensemble des profondeurs. Elle ne
mesure aucun coût physique et n’exclut pas une mémoire finie pour une
profondeur bornée. Les [tests de progression](../Tests/Godel/GodelTheoryProgressionTransversalRegression.lean#L209-L269)
contrôlent le rôle de la dynamique. Remplacer la transition par l’identité
confond les rangs 0 et 1. Réinitialiser le côté confond les deux côtés
dès le premier pas.

## Portée de la formalisation

La branche autonome construit :

- `SemanticRegime` ;
- `ExactLogicalCorrespondence` ;
- `CompleteRelationalTotalization` ;
- `ConstitutedRelationalTotalization`, qui conserve la correspondance source ;
- `FoundationalPriority`, qui impose la formation de la correspondance avant
  celle de la totalisation dans toute interprétation exacte de la grammaire ;
- leurs conversions constructives et leurs lois d’aller-retour ;
- `RelationalCompletenessContrast` dans `Type` ;
- `ConstitutedRelationalCompletenessContrast`, dont `eraseProvenance` est la
  vue oubliant explicitement cette source ;
- une syntaxe du premier ordre à portées ;
- les structures, l’évaluation et la conséquence de Tarski ;
- un calcul de dérivations positives.

La branche gödelienne autonome comprend aussi l’instance en arithmétique
de Heyting, le grouping exécuté, la séparation des terminaux dans toute
réalisation exacte du contrat de clôture et l’obstruction à une mémoire
finie pour le contrat transversal de la progression.

La frontière externe contient, d’une part, la preuve de correction règle par
règle du calcul autonome et, d’autre part, la complétude générale Foundation
épinglée. Le certificat HA et le rejet
`FirstOrderCompleteness.ExternalClassical.FoundationBoundary.rejectHeytingArithmeticRelationalTotalization`
sont constructifs et sans axiome. Le contraste terminal combiné
`FirstOrderCompleteness.ExternalClassical.FoundationBoundary.heytingArithmeticConstitutedCompletenessContrast`,
parce qu’il conserve le cas complet Foundation, possède exactement la même
fermeture axiomatique que ce cas complet :

- `propext` ;
- `Classical.choice` ;
- `Quot.sound`.

Le commit Foundation est fixé à
`653e94fe1cb16eae9eb66b4202398c04844fd9e0`. Aucun module autonome n’importe
cette frontière.

## Conclusion

Les régimes complet et incomplet fournissent deux réalisations mathématiques
opposées de cette même théorie de formation :

- dans le cas complet, la relation exacte et réciproque est constituée avant la
  totalisation relationnelle ;
- dans le cas incomplet, la vérité et la non-prouvabilité sont constituées avant
  le rejet de la conversion totalisante.

Ainsi, une constitution relationnelle peut atteindre une exactitude globale,
exhaustive et réciproque indépendamment de toute totalisation. La totalisation
dépend de la constitution : elle réussit lorsque la complétude est déjà
constituée et échoue lorsqu’elle tente de produire une direction réfutée.

Cette antériorité n’est ni le seul ordre des imports, ni la provenance d’un
constructeur particulier. Toute formation admissible de totalisation retient
une formation de correspondance antérieure ; toute interprétation exacte des
formateurs factorise par cette source ; la lecture inverse consomme l’objet
aval déjà formé. Le terme Foundation instancie cette structure, et le contraste
terminal conserve son témoin jusqu’à la conclusion.

Dans l'instance de Gödel, cette priorité est réalisée par les rôles internes de
production et de certification puis par le rôle final de continuation. Leurs
occurrences restent distinctes. Dans la théorie de formation, aucune
représentation exacte de la grammaire ne peut effacer cet ordre ni contourner
la factorisation par la correspondance constituée en amont.

Dans la voie affirmative d’admission, la décision produite conduit à
`Empty`, dont `Empty.elim` tire le résultat propositionnel `False`.
Dans la voie opérationnelle, la convergence calculée subsiste et le
certificat impose une distinction à toute mémoire exacte. Au stade suivant,
la nouvelle théorie peut prouver l’ancienne phrase et produit sa propre
phrase indémontrable. Ces résultats précisent ce qui peut continuer après
une obstruction et ce qui doit rester distinct au cours de cette continuation.

> **La constitution est donc fondationnellement antérieure à la totalisation.
> Cette antériorité possède la forme démontrée d'une causalité constitutive de
> formation.**
