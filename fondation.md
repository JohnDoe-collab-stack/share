# Critères d'une fondation constitutive

## Objet

Ce document fixe les critères permettant d'évaluer si le noyau commun de
`constitutive-circularity` constitue :

1. une architecture cohérente pour organiser des développements
   mathématiques ;
2. une fondation relative à la théorie des types de Lean ;
3. un langage interne dont le degré d'autonomie est explicitement établi ;
4. une fondation générale pour une classe explicitement définie de théories
   mathématiques ;
5. une couverture fondationnelle contenant toute mathématique visée.

L'évaluation porte exclusivement sur le cadre commun. Elle prend pour
autorité les modules génériques, leurs signatures complètes, leurs corps de
preuve et leur graphe de dépendances.

### Statut de la révision du 30 novembre 2026

La présente révision intègre le chantier reconstructif P0–P17 et la fermeture
constructive de U07 et U24 dans `main`, par l'intermédiaire de la branche
d'intégration `codex/reconstruction-main-integration`, dont les commits sont
signés. Elle distingue trois statuts :

- les théorèmes Lean effectivement élaborés dans cette révision ;
- leur portée fondationnelle relative au noyau hôte Lean ;
- leur enregistrement scientifique, fixé contre le commit technique signé
  `8630159aa75023c9245f0461ac7545ce8ecba22c`, avec les statuts de revue
  conservés explicitement dans le registre du dépôt.

`K₀` conserve son statut historique. La classe évaluée pour le verdict `C`
est désormais `K₁ᵖ`, définie précisément au §4.1. Les extensions `K₁ᑫ`,
`K₁ᵁ` et `K₁∞` sont enregistrées séparément et ne reçoivent pas ce verdict
par transport documentaire.

## 1. Principe directeur

Une fondation constitutive organise les mathématiques suivant l'ordre de leur
formation :

```text
primitives relationnelles et témoins positifs
→ ressources et supports construits
→ histoires et occurrences constituées
→ passages effectivement produits
→ globalités relationnelles réalisées
→ grammaires strictement positives
→ formations et histoires de formation
→ objets, jugements et dérivations constitués
→ checkers, modèles et interprétations
→ contrats, réalisations exactes et frontières
→ projections classiques et autorité représentationnelle
→ mesures et readouts aval
```

Chaque couche consomme des objets déjà produits. Les types dépendants
conservent la provenance, les projections exposent des lectures déterminées et
les mesures interviennent après la constitution de leurs objets.

## 2. Un socle et deux axes à distinguer

### 2.1 Fondation d'organisation

Le cadre possède ce statut lorsque son ordre constitutif fournit une place
précise aux relations, preuves, exécutions, représentations, égalités,
frontières et mesures d'un développement formel.

### 2.2 Fondation relative

Le cadre possède ce statut lorsque ses constructions et théorèmes sont
formalisés dans une logique hôte fixée, ici la théorie des types de Lean, et
qu'ils fournissent dans cette logique une métathéorie commune de la
constitution et de la représentation.

### 2.3 Axe d'autonomie

L'autonomie mesure la manière dont le langage et ses preuves sont représentés
et vérifiés. Une syntaxe réifiée, un vérificateur interne de ses jugements et
une métathéorie explicite constituent un langage interne contrôlé. Une
formalisation dont le noyau de vérification dépend de Lean conserve le statut
relatif à Lean. Un statut autonome supplémentaire exige un vérificateur dont
l'autorité d'exécution et de validation est définie indépendamment de ce noyau
hôte, avec une comparaison certifiée entre les deux.

### 2.4 Axe de couverture

Le cadre possède ce statut pour une classe de théories `K` lorsqu'il fournit
son propre langage générique de théories et une traduction certifiée de chaque
théorie de `K`, avec préservation et réflexion des jugements pertinents.

La couverture mesure l'étendue de la classe `K`. Elle reste distincte de
l'autonomie : une fondation relative peut couvrir une classe vaste, tandis
qu'une fondation autonome peut viser une classe étroite. Tout résultat final
annonce donc séparément son statut d'autonomie et son statut de couverture.

La revendication « fondation pour toute mathématique » exige donc une
définition explicite de `K` et un théorème universel de représentation.

## 3. Critères du noyau constitutif commun

### C01 — Primitives relationnelles

Le cadre reçoit ou construit des relations proof-relevant dont les témoins
positifs appartiennent à `Type`. Les relations portent l'autorité du passage
et restent distinctes de leurs lectures propositionnelles ou numériques.

### C02 — Dépendances typées

Les sorties d'une étape indexent les types consommés par l'étape suivante.
L'ordre de formation apparaît dans les signatures et dans les corps des
constructions.

### C03 — Production positive

Une opération productive retourne conjointement :

```text
cible produite
+ témoin du passage exact
+ données dépendantes formées pendant ce passage
```

Le résultat conserve l'autorité de son exécution.

### C04 — Histoires et occurrences

Une histoire est formée par des passages orientés. Une occurrence appartient à
une histoire précise et conserve l'étape qui l'a constituée. La chronologie
structurelle précède sa mesure naturelle.

### C05 — Ressources et supports

Les références, valeurs, ports et formations conservent leurs indices. Une
extension de support transporte les anciennes références et produit les
nouvelles avec leurs lois de lecture.

### C06 — Transport exact

Un transport exact fournit deux fonctions et leurs deux lois ponctuelles de
retour. Il exprime une correspondance constructive entre données, tout en
conservant la distinction de leurs types et de leurs statuts.

### C07 — Runtime constitutif

Le runtime reçoit une histoire atteinte et une avance effectivement produite.
Il fournit :

- l'histoire suivante ;
- l'état atteint suivant ;
- le transport exact des occurrences antérieures ;
- l'occurrence fraîche ;
- la classification exhaustive des occurrences suivantes ;
- la conservation de la localisation des anciennes occurrences.

La signature actuelle exprime une étape séquentielle ajoutant exactement une
occurrence fraîche.

### C08 — Recherche exécutée

`SearchSystem` sépare l'état, les continuations et leur acceptation sans
supposer de décision ni de viabilité. Les sous-couches exécutables ajoutent
les listes finies de candidats, les décisions, les frontières, les codes et
les transports. Dans ces sous-couches, une réussite conserve son témoin
positif. Un échec calculé conserve son égalité d'exécution et alimente
seulement les constructions dont il constitue réellement une prémisse.

### C09 — Regroupement opérationnel

Une image opérationnelle produit, pour chaque source, une cible et une
production dépendante. `ProducedTargetOccurrence` conserve une source, une
cible et un reçu de production indexé par cette source et cette cible. La
construction canonique `image.produce source` emploie effectivement
`image.execute source`. Une occurrence du même type peut également être
fournie avec son propre reçu ; son égalité à la sortie canonique constitue
alors une loi supplémentaire.

Un regroupement conserve deux de ces occurrences typées et atteste leur
convergence par :

```text
cible gauche = cible droite
```

Cette égalité constitue une globalité au niveau de la cible. Les sources et
leurs productions restent présentes dans le regroupement complet. La
provenance typée par le reçu et la provenance exécutée par `image.produce`
restent ainsi explicitement distinguées.

### C10 — Action et cohérence

Une action relationnelle transporte les charges dépendantes et prouve leur
préservation. La cohérence de plusieurs chemins constitue une donnée ou un
théorème distinct de la seule convergence de leurs endpoints.

### C11 — Contrat de continuation

Un contrat fixe :

- la transition suivante ;
- les événements ;
- les observations ;
- les types dépendants de témoins d'autorisation ;
- la décision constructive de ces autorisations.

Il détermine les expériences futures finies pertinentes et leurs résultats.

### C12 — Réalisation exacte

Une réalisation exacte fournit :

- une mémoire et son contrat réduit ;
- une projection des sources vers la mémoire ;
- un transport exact des témoins d'autorisation ;
- l'exactitude des transitions ;
- l'exactitude des événements ;
- l'exactitude des observations.

L'égalité de deux mémoires projetées entraîne l'égalité de leurs futurs et le
transport exact de leurs témoins d'autorisation.

### C13 — Nécessité représentationnelle

Une distinction positivement certifiée produit une obligation universelle :

```text
certificat de séparation relatif au contrat C
→ distinction dans toute réalisation exacte de C
```

Deux routes génériques participent déjà à cette nécessité : la séparation des
futurs observables et l'incompatibilité exacte des types de témoins
d'autorisation.

### C14 — Obstruction de factorisation

Le cadre raccorde sur les mêmes occurrences :

```text
égalité des cibles opérationnelles
+ séparation contractuelle produite
→ mémoires exactes distinctes
→ obstruction de factorisation par la seule cible
```

Un habitant du grouping atteste et conserve l'égalité opérationnelle. La
sémantique contractuelle générique est indexée par les productions dépendantes
portées par ces mêmes occurrences. Cette indexation garantit le raccord des
types ; elle n'impose pas que chaque composant générique inspecte le contenu
interne du reçu. Le contrat et l'exactitude fixent ensuite la portée
représentationnelle de leur séparation.

Une réalisation concrète revendiquant une consommation constitutive démontre
séparément que ses readouts et ses comparaisons utilisent effectivement les
reçus stockés. Une revendication de provenance issue de l'exécution canonique
ajoute encore les égalités reliant les occurrences retenues à
`image.produce` sur leurs sources.

### C15 — Familles et infinité représentationnelle

Une famille paire à paire séparée établit constructivement :

```text
i ≠ j → mémoire(i) ≠ mémoire(j)
```

Une égalité décidable positive sur le type des indices convertit cette loi en
`Function.Injective`. Une famille dénombrable indexée par `Nat` possède cette
décidabilité et produit une injection de `Nat` dans toute mémoire exacte. Elle
exclut alors toute présentation positivement finie de cette mémoire.

### C16 — Segmentation et rôle résiduel

Le cadre distingue :

- les rôles internes déjà réalisés ;
- les occurrences anciennes ;
- les occurrences nouvelles ;
- le rôle résiduel ;
- la frontière canonique ;
- le maintien d'un même régime.

La route riche reçoit :

- une réalisation exacte des rôles internes ;
- des embeddings des occurrences anciennes et nouvelles ;
- leur disjonction ;
- l'injectivité de l'embedding nouveau ;
- un étiquetage des occurrences combinées ;
- la conservation des labels internes ;
- l'injectivité de cet étiquetage ;
- un rôle résiduel contractible ;
- une occurrence nouvelle positive.

Elle en dérive un `ResidualDeterminationCore` dont les champs sont
l'injectivité du label nouveau et l'impossibilité de réutiliser un rôle
interne. Ce noyau, le rôle résiduel contractible et l'occurrence nouvelle
positive dirigent toute occurrence supplémentaire vers le centre du rôle
résiduel et établissent l'unicité de l'occurrence nouvelle dans le noyau
considéré.

### C17 — Régime obstrué

Une frontière canonique, une continuation distinguée, un témoin positif
d'extension, l'irréflexivité de cette extension, un habitant canonique du
régime, une analyse de chaque candidat admis et le rejet des tentatives
résiduelles produisent une classification exacte. Cette classification exclut
la continuation distinguée et toute extension de la frontière portant le même
régime.

### C18 — Circularité constitutive

Une `CircularPresentation` constitue :

- une spine relationnelle ;
- les positions dont sont dérivés les rôles internes ;
- deux endpoints séparés ;
- une différence initiale et sa provenance ;
- un type de boucle totale ;
- la construction d'une boucle depuis une identification des endpoints ;
- la contraction des pôles produite par toute boucle totale ;
- le rejet de la contraction des pôles.

Ces données séparent trois interfaces : la spine relationnelle, la jonction
terminale compatible et la fermeture des endpoints. Le témoin canonique
`junctionWithSeparatedEndpoints` conserve ensemble la jonction terminale et
la séparation des endpoints. Leur non-substitution est explicite :

```text
rejectFinalJunctionAsIdentification P :
  (FinalJunctionCompatibility P →
    P.leftEndpoint = P.rightEndpoint) → Empty
```

La compatibilité terminale ne peut donc pas être consommée uniformément comme
identification des endpoints dans la même présentation. Ce résultat ne
redéfinit pas l'égalité. Il expose le point exact où une identification
fermante produirait une boucle totale, contracterait la différence initiale et
serait rejetée.

La réalisation exacte quantifie ensuite structurellement les rôles et les
occurrences. Pour une continuation positive portant un `CircularRefinement`,
le champ `realizesFinal` fournit une `BilateralClosureAttemptAt`. Cette
tentative contient les totalisations explicite et implicite. Chacune produit
une contraction de la différence initiale. Les rejets directs consomment
l'obstruction portée par l'attachement. La couche interprétative construit en
plus le certificat reliant cette obstruction à l'obstruction initiale
transportée, puis fournit les deux readouts de rejet qui consomment ce raccord.

La présentation, la réalisation exacte, le raffinement et la tentative
bilatérale forment donc quatre étapes distinctes de la chaîne circulaire.

La classification exacte obtenue est internalisée comme un système d'identité
basé. Pour toute histoire engendrée `H`, le noyau construit :

```text
ExactSortTransport
  (perimeterDeployment P = H)
  (ConstitutedCircularRefinement P H)
```

avec des applications explicites dans les deux sens et leurs deux lois
d'aller-retour. Le reçu constitué d'admission circulaire est donc exactement
la fibre d'identité au déploiement canonique du périmètre ; le type brut
`CircularRefinement` continue de conserver ses données de preuve plus riches.

### C19 — Persistance d'une détermination

Un passage produit transporte la même détermination indexante vers une couche
nouvelle. La détermination persiste, tandis que les témoins propres à chaque
couche se renouvellent. Le noyau commun fournit l'interface générique
`ConstitutiveDeterminationTransport`. Sa réalisation actuellement établie
transporte l'obstruction de fermeture et l'origine historique le long des pas
périmétraux produits.

La définition canonique est donc : **l'identité constitutive est la
persistance de la même détermination malgré le changement de couche, sous
l'action composée des passages effectivement produits.** Les couches source
et cible restent distinctes ; c'est la détermination qui demeure identique,
et non les couches.

Ces passages forment en outre un `ConstitutiveIdentitySystem` dirigé : ils ont
une identité, une composition, les deux unités et l'associativité. Les
histoires sont le système libre engendré par les pas produits. Toute
interprétation des pas se prolonge canoniquement aux histoires, et ce
prolongement est ponctuellement unique. L'action sur une détermination possède
ses lois réflexive et composée ; elle est elle aussi l'unique prolongement
ponctuel de l'action élémentaire.

La relation publique
`ConstitutivePersistence action sourceRealization targetRealization` réifie
ce résultat. Elle conserve le passage produit et l'équation établissant que
son action sur la réalisation source donne exactement la réalisation cible.
Le même indice de détermination apparaît dans les deux réalisations, tandis
que les couches restent distinctes.

La projection `realizations` oublie ce passage et cette exactitude pour ne
conserver que la paire des réalisations. Cette projection n'est pas inversible
en général : un contre-modèle constructif à deux couches possède une
réalisation de la même détermination dans chaque couche, mais aucun passage de
la source vers la cible. La coexistence constitue donc moins de données que la
persistance constitutive réalisée.

Dans la présentation circulaire, le certificat terminal conserve ensemble les
actions sur l'obstruction et la provenance, l'alignement fini des occurrences,
la jonction terminale positive et la séparation des endpoints. La même
frontière rejette toute fonction qui transformerait uniformément cette
jonction en égalité des endpoints.

Les projections `closurePersistence` et `provenancePersistence` consomment
directement les actions déjà stockées dans ce certificat. Elles conservent
l'histoire produite comme passage et ne reconstruisent indépendamment ni
l'obstruction ni la provenance.

La persistance de l'obstruction est désormais raccordée jusqu'aux deux
frontières de fermeture bilatérale. `rootedClosurePersistence` la construit
le long de l'histoire enracinée exacte. `RootedClosurePersistenceTarget`
reçoit une réalisation terminale explicite ; `target_exact` consomme
`persistence.targetExact` et `passageExact` pour établir qu'elle procède de
cette histoire. `FinalBoundaryClosurePersistence` conserve cette production,
la réalisation réindexée vers la cible de l'interprétation finale et son
exactitude. `transported_is_produced` consomme l'égalité de production et
l'égalité de réindexation. `TerminalPersistenceIndex` conserve le passage
historique, la réalisation terminale et son transport de frontière. Le
passage en `Type` est la composante discriminante ; les deux réalisations
restent raccordées par les équations d'exactitude. `storedIndex` les projette du certificat, tandis que
`producedIndex` les calcule depuis l'histoire effective. Le théorème
`index_is_produced` identifie les trois champs en consommant `passageExact`,
`targetIsProduced` et `transported_is_produced`.
`PersistenceIndexedBilateralClosureAttemptAt` indexe la tentative par ce
triplet, puis `producedAttempt` transporte son type dépendant de l'index
stocké vers l'index produit. Le passage est une histoire dans `Type` : ce
transport ne peut donc pas être effacé par irrélevance des preuves. Les deux
rejets n'acceptent que `producedIndex` : `storedIndex` ne peut pas les
atteindre directement. Ils consomment la réalisation de frontière portée par
l'index produit avant d'atteindre la contradiction.
Les théorèmes
`rejectExplicitAttemptThroughClosurePersistence` et
`rejectImplicitAttemptThroughClosurePersistence` construisent ce certificat
terminal puis appellent ces rejets certifiés. La provenance constitutive reste
donc présente dans le même objet
terminal ; elle n'est pas reconstruite depuis le verdict.

Le résultat est paramétré par toute présentation circulaire. Il est donc
applicable à la présentation périmétrale de l'instance Gödel, qui construit
déjà l'histoire, l'interprétation finale et la tentative bilatérale requises.
Les modules Gödel publics n'exposent cependant pas encore les deux corollaires
spécialisés ; ce raccord d'instance reste distinct du théorème circulaire
générique désormais établi.

Cette identité constitutive reste distincte de l'égalité interne, de
l'identité basée de `BasedIdentitySystem`, de l'identification contractuelle
et de l'égalité observationnelle. Toute extension de ce statut à l'ensemble
des couches productives demande une réalisation propre à leurs passages.

### C20 — Spécification et interprétation

La spécification énonce les conditions applicables à des objets déjà formés.
L'interprétation relie des représentations constituées et conserve leurs
accords exacts. Admission, satisfaction, réalisation et adéquation demeurent
des statuts distincts.

### C21 — Mesures aval

Longueur, largeur, cardinalité, profondeur et coût mesurent des objets déjà
constitués. Chaque mesure indique l'objet mesuré, les paramètres fixés et la
lecture qu'elle effectue.

### C22 — Architecture exécutable

L'arbre de fichiers, les namespaces, les imports et la progression des preuves
expriment le même ordre. Chaque déclaration possède une autorité unique. Une
couche importe uniquement ses fondations ou des couches antérieures.

### C23 — Discipline constructive

Les données constitutives sont construites positivement. Les récursions sont
compilables. Les audits axiomatiques exposent les dépendances réelles des
déclarations. Les readouts logiques restent des conséquences de données plus
riches.

### C24 — Globalité prescrite, produite et réalisée

Le régime de production, la spécification exhaustive des rôles, la génération
canonique et la réalisation exacte sont des autorités distinctes. La
précédence, l'adjacence, la localisation et la persistance sont constituées
avant toute lecture numérique.

### C25 — Quantité constituée et exactitude quantitative

Le naturel constitué est produit depuis une globalité déjà réalisée. Son
origine, son successeur, son induction et sa récursion précèdent sa comparaison
avec `Nat`. Une présentation finie exacte relie ensuite les occurrences à leur
cardinalité et établit l'invariance de cette détermination sous transport
exact.

### C26 — Autorité constructive des projections scindées

Pour un contrat, une source, une mémoire et une projection scindée, les lois
exactes sur les fibres construisent une réalisation exacte. Réciproquement,
une réalisation exacte dont la projection est fixée extrait ces lois. Les
deux directions sont des transformations positives dans `Type`.

### C27 — Relativité contractuelle de l'autorité représentationnelle

Une même globalité et une même lecture quantitative peuvent fournir une
mémoire exacte pour un contrat et être insuffisantes pour un autre. La
suffisance ou l'obstruction dépend des transitions, événements, observations
et admissions que le contrat exige de conserver.

### C28 — Formation positive générique et provenance des prémisses

Une grammaire strictement positive produit ses arbres, histoires, occurrences
et références de prémisses avant leurs projections. Une référence historique
consomme l'histoire enfant retenue et conserve son plongement exact dans
l'histoire parente ; ses constructeurs d'autorité restent privés.

## 4. Critères d'une fondation générale des théories

### U01 — Théorie comme objet interne

Le cadre définit une structure générique `ConstitutiveTheory` ou son
équivalent, contenant explicitement les composants dont dépend une théorie.
Cette autorité comprend des codes réifiés de signatures et de règles. Une
simple structure paramétrée par des types hôtes déjà interprétés décrit une
interface ou un modèle ; elle ne suffit pas à constituer le langage interne.

### U02 — Contextes et portées

La structure représente les contextes, extensions de contexte, variables et
conditions de bonne formation. La syntaxe est intrinsèquement portée ou
accompagnée d'un jugement explicite et décidable de portée.

### U03 — Sortes, termes et propositions

Elle représente les sortes ou types, les termes, les propositions et leurs
indices contextuels.

### U04 — Jugements et dérivations

Elle distingue les jugements de formation, typage, égalité, preuve et
admissibilité. Les dérivations sont des données positives dont la provenance
est conservée et dont la validité est vérifiable à partir des règles réifiées.
Syntaxe, dérivation et modèle forment trois autorités distinctes.

### U05 — Substitution et affaiblissement

La substitution, le renommage, l'affaiblissement, l'échange, la contraction et
la composition sont définis constructivement dans les régimes qui les
admettent, avec leurs lois de cohérence.

### U06 — Égalité interne

La théorie précise l'égalité définitionnelle, l'égalité propositionnelle, les
congruences, les extensions définitionnelles et les transports associés. Les
niveaux d'égalité gardent leurs statuts respectifs. Ces jugements sont
constitués dans la couche théorie avant leur réalisation éventuelle par une
normalisation, une convergence ou un grouping.

### U07 — Formeurs mathématiques

La classe visée déclare les formeurs qu'elle exige : fonctions dépendantes,
paires dépendantes, sommes, identités, inductifs, coinductifs, quotients
admissibles, univers ou autres objets pertinents. Chaque formeur expose ses
règles de formation, d'introduction, d'élimination et de calcul, ainsi que les
lois d'unicité revendiquées.

### U08 — Sémantique et modèles

La structure définit ses interprétations, modèles et morphismes. Les
conditions de fidélité théorique portent les contextes, substitutions, types,
termes et jugements concernés. Les théorèmes de correction et de complétude
annoncés précisent leur langage, leur classe de modèles et leur direction.

Lorsqu'une interprétation fournit un paquet opérationnel exact, un bridge peut
en dériver un `FutureContract` et une `ExactRealization`. Ce paquet comprend :

- le readout opérationnel ;
- le contrat réduit ;
- les transports aller et retour des autorisations ;
- leurs deux lois ponctuelles de retour ;
- l'exactitude de `next`, de `event` et de `read`.

Le readout constitue donc un composant du raccord, pas son autorité complète.
La réalisation obtenue reste l'autorité de la fidélité opérationnelle,
contractuelle et proof-relevant à ce contrat ; elle ne remplace pas la notion
générale de modèle ou d'interprétation d'une théorie.

### U09 — Traduction constitutive

Pour chaque théorie `T` de la classe `K`, une traduction construit :

```text
T
→ théorie constitutive C(T)
```

Cette traduction conserve les contextes, termes, jugements, dérivations,
égalités et modèles choisis dans la portée.

### U10 — Préservation

Tout jugement dérivable dans `T` possède une dérivation constituée dans
`C(T)`.

### U11 — Réflexion

Pour tout jugement source `j`, toute dérivation constitutive dont la conclusion
est exactement `encodeJudgment j` produit une dérivation source de `j`. La
réflexion porte ainsi sur toutes les dérivations de la conclusion encodée, et
pas seulement sur les termes déjà construits par `encodeDerivation`.

### U12 — Conservativité

La traduction préserve la force démonstrative annoncée. Toute proposition du
langage source obtenue par le passage constitutif possède une preuve dans la
théorie source, selon la portée de conservativité fixée. La conservativité au
niveau des jugements repose sur les deux fonctions suivantes :

```text
encodeJudgment : JudgmentT → JudgmentC

encodeDerivation : DerivationT j → DerivationC (encodeJudgment j)
reflectDerivation : DerivationC (encodeJudgment j) → DerivationT j
```

La totalité de `reflectDerivation` sur la conclusion encodée interdit qu'une
dérivation constitutive supplémentaire prouve un jugement source sans preuve
source correspondante.

La loi supplémentaire :

```text
reflectDerivation (encodeDerivation d) = d
```

exprime une rétraction fidèle des dérivations sources. Elle renforce la
conservativité des jugements sans en constituer une condition nécessaire.

### U13 — Fidélité des égalités

La traduction précise quelles égalités sont préservées, réfléchies ou lues par
projection. Elle traite séparément égalité opérationnelle, égalité
représentationnelle, égalité comportementale et égalité interne de la théorie
source.

### U14 — Théorèmes constitutifs

Le cadre formalise la chaîne :

```text
formation du contrat
→ production des objets et certificats
→ dérivation du théorème
→ portée sur toutes les transformations satisfaisant le contrat de fidélité
  explicitement fixé
```

Le contenu du théorème et la provenance de sa démonstration restent
distingués et raccordés.

### U15 — Généralité du runtime

Le runtime représente les modes de production requis par `K`. Une preuve de
normalisation vers le runtime séquentiel actuel ou une généralisation de
l'autorité traite les productions multiples, dépendantes, parallèles,
infinitaires ou coinductives présentes dans la classe visée.

Pour la première classe finitaire, la dérivation reçoit une représentation
positive calculable. Deux présentations sont admissibles :

- un arbre inductif fini parcouru en ordre postfixe ;
- un graphe fini positivement énuméré, muni d'une égalité décidable sur ses
  nœuds et d'une relation de dépendance calculable.

Dans le second cas, le raccord attendu prend la forme :

```text
graphe de dérivation positivement énuméré, fini et acyclique
à conclusion unique
→ ordre topologique de ses applications de règles
→ histoire séquentielle
→ une occurrence fraîche par jugement dérivé
→ références exactes vers les prémisses
```

La première implémentation peut retenir l'arbre inductif et dériver directement
son parcours séquentiel ; elle doit alors prouver que chaque prémisse précède
la conclusion qui la référence. Le théorème de linéarisation constitue dans
les deux présentations une obligation propre. Les règles
infinitaires, coinductives, parallèles ou à conclusions multiples restent hors
de cette première portée tant qu'un encodage exact ou une autorité généralisée
n'est pas construit.

### U16 — Généralité du grouping

Les jugements internes de la théorie déterminent les formes d'identification
pertinentes pour `K`. Le grouping réalise ensuite les convergences,
normalisations ou identifications opérationnelles choisies : cibles communes,
quotients admissibles, congruences ou diagrammes. Chaque réalisation conserve
les sources et témoins nécessaires à sa portée exacte.

Le grouping actuel établit une égalité Lean entre les cibles de deux
occurrences conservées. Le normalisateur actuel couvre une classe finie,
terminante et localement confluente. Les quotients généraux, l'égalité
propositionnelle et les cohérences supérieures demandent des autorités
supplémentaires ; ils ne sont pas obtenus par la seule égalité des cibles.

### U17 — Cohérences supérieures

Lorsque `K` contient des structures homotopiques ou catégoriques supérieures,
le cadre représente les égalités entre témoins, leurs compositions et leurs
lois de cohérence.

### U18 — Fini, infini et coinductif

La portée précise les constructions finitaires, dénombrables, infinitaires et
coinductives admises. Chaque passage vers l'infini possède une construction ou
un principe formel identifié.

### U19 — Calcul et adéquation

Les opérations exécutables du cadre calculent les objets annoncés. Une
adéquation relie l'exécution, la sémantique et les jugements internes de la
théorie traduite.

### U20 — Indépendance des lectures aval

Une mesure, un readout ou une représentation choisie expose une conséquence
du tout constitué. Les théorèmes de fidélité caractérisent exactement ce que
cette lecture conserve.

### U21 — Rapport à la logique hôte

Le cadre documente les primitives reçues de Lean et classe séparément son
autorité de vérification : fondation relative à l'hôte, langage interne réifié
vérifié par l'hôte, ou vérification autonome munie d'une comparaison certifiée.
La fermeture de ce critère exige un statut explicite ; elle n'exige pas par
elle-même le niveau autonome maximal. La généralité de la classe couverte est
évaluée sur l'autre axe.

### U22 — Préservation de la bonne formation et du typage

Les opérations structurelles et les réductions internes conservent la bonne
formation des contextes, le typage des termes et la validité des jugements.
Les théorèmes correspondants précisent les formes de réduction et de
substitution auxquelles ils s'appliquent.

### U23 — Réduction, normalisation et canonicité

Pour chaque sous-classe calculatoire de `K`, la métathéorie fixe les propriétés
requises parmi : progrès, préservation du typage, normalisation faible ou
forte, confluence, canonicité et décidabilité du jugement. Chaque propriété
possède une portée et un théorème séparés.

### U24 — Cohérence et non-trivialité relatives

La fondation construit un modèle ou une interprétation relative établissant
la cohérence ou la non-trivialité de la théorie interne, selon la force
annoncée. Les hypothèses de la logique hôte et les principes transférés sont
énumérés dans l'énoncé.

### U25 — Univers, tailles et cumulativité

La classe `K` déclare explicitement son régime d'univers et de tailles. Une
première classe petite et finitaire peut fixer un univers, exclure la
cumulativité et construire les relèvements ponctuels dont sa traduction a
besoin. Une classe portant plusieurs niveaux traite les contraintes de taille,
la cumulativité et les passages entre petits et grands objets ; ses traductions
préservent ces niveaux ou fournissent les relèvements certifiés requis.

La couche fondationnelle ne déduit pas cette généralité des interfaces aval
actuelles : certaines d'entre elles partagent encore un même niveau d'univers
entre sources, entrées et mémoires, et certaines descriptions sont petites.

### U26 — Morphismes et composition des théories

Le cadre représente les morphismes de signatures ou de théories, leur
composition, les extensions de théorie et les imports modulaires. La
traduction constitutive respecte les identités et la composition, avec les
cohérences annoncées.

### U27 — Régimes logiques explicites

La classe `K` déclare les principes logiques admis : raisonnement constructif,
raisonnement classique, choix, extensionalité, quotients et principes
supplémentaires. Chaque régime possède un contrat explicite et une portée
distincte.

### U28 — Comparaison avec une fondation de référence

La portée générale est éprouvée par une traduction d'une fondation de
référence explicitement choisie, par exemple une théorie des types dépendants
ou une théorie des ensembles. La comparaison établit les propriétés de
préservation, réflexion et conservativité revendiquées. Elle fournit un
critère de couverture indépendant du simple choix de la classe `K`.

### U29 — Théorème de couverture

La prétention universelle prend la forme d'un théorème quantifié :

```text
∀ T ∈ K,
  il existe C(T) tel que
  les objets, jugements, dérivations, égalités et modèles de T
  sont préservés et réfléchis selon la portée annoncée.
```

La définition de `K` appartient à l'énoncé. Les propriétés préservées et
réfléchies appartiennent également à l'énoncé.

### 4.1 Classe couverte : `K₁ᵖ`

`K₁ᵖ` désigne exactement la famille des habitants de
`ReconstructibleTheory` :

- la donnée variable est une `K1pBindingSignature`, composée d'un nombre fini
  de symboles relationnels et de leur arité ;
- le régime logique est constructif et le régime d'univers est petit,
  non cumulatif ;
- les contextes, types, termes, arguments relationnels et polynômes sont
  intrinsèquement indexés par leur portée de De Bruijn ;
- l'inventaire fermé contient 29 formeurs syntaxiques : huit de type,
  dix-sept de terme et quatre polynomiaux ; les deux formeurs de contexte
  portent l'inventaire d'objets à 31 ;
- les jugements appartiennent à six familles : contexte bien formé, type bien
  formé, polynôme bien formé, typage, égalité de types et égalité de termes ;
- les 60 familles de règles ont des prémisses finies calculées et une
  conclusion unique calculée ;
- la cible constituée, les checkers, les formations, les projections et les
  retours sont calculés depuis la signature, non stockés comme autorités
  remplaçables.

Le type `unit` expose formation, introduction, élimination non dépendante et
calcul `β`. `polynomialMap` expose les calculs des quatre codes polynomiaux,
produit inclus. Aucune loi `η` de `unit`, normalisation générale, confluence ou
canonicité générale n'est ajoutée à cette définition.

### 4.2 Matrice U01–U29 pour `K₁ᵖ`

| Critère | Statut | Autorité ou portée exacte |
| --- | --- | --- |
| U01 | établi | `ReconstructibleTheory` calcule la théorie depuis sa signature et ses deux régimes |
| U02 | établi | contextes et portées intrinsèques, variables de De Bruijn |
| U03 | établi | types, termes, relations et polynômes strictement positifs |
| U04 | établi | six jugements, 60 règles calculées, dérivations positives |
| U05 | établi dans la portée déclarée | renommage, affaiblissement et substitution avec reçus typés |
| U06 | établi dans la portée intentionnelle | égalités de types et de termes, congruences, identité et transports déclarés |
| U07 | établi | 31 formeurs d'objets ; `unitElim`, `betaUnit` et `betaPolynomialMapProduct` ferment l'inventaire annoncé |
| U08 | établi relativement aux algèbres reçues | satisfaction, correction, transports et lois de retour ; aucune complétude sémantique générale |
| U09 | établi | cible constituée distincte et non identitaire |
| U10 | établi | toute dérivation source est transportée vers la cible |
| U11 | établi | réflexion des dérivations dont la conclusion est exactement encodée |
| U12 | établi | traduction conservative et rétractions proof-relevant |
| U13 | établi dans la portée déclarée | round-trips, naturalité et transports exacts |
| U14 | établi pour la traduction | contenu dérivé et provenance de sa production sont raccordés |
| U15 | établi dans la portée finitaire | histoires postfixes, prémisses antérieures à la conclusion |
| U16 | fermé par délimitation | l'égalité interne est celle du système réifié ; aucun grouping n'est imposé |
| U17 | hors de la classe | aucune cohérence homotopique ou catégorique supérieure revendiquée |
| U18 | fermé par la frontière de classe | dérivations et listes de prémisses finies ; la coinduction appartient à `K₁∞` |
| U19 | établi dans la portée déclarée | checker exécutable d'un code reçu et correction relative |
| U20 | établi | projections, quantité et suffisance représentationnelle sont séparées |
| U21 | fermé par le statut `I` | langage interne réifié, toujours vérifié par Lean |
| U22 | établi | inversions de formation et admissibilités structurelles |
| U23 | fermé par portée explicite | règles de calcul réifiées ; aucune décision générale de dérivabilité |
| U24 | établi relativement à Lean | modèle booléen concret, obstruction `BooleanTyping true false`, indérivabilités source et cible |
| U25 | établi pour la classe | régime petit et non cumulatif ; `K₁ᵁ` reste une extension séparée |
| U26 | établi au niveau des systèmes vérifiés | identité, composition et transport des dérivations |
| U27 | établi | régime constructif explicite |
| U28 | établi pour `K₁ᵖ` | référence indépendante totale sur 31 formeurs d'objets, six jugements et 60 règles |
| U29 | établi pour `K₁ᵖ` | couvertures structurelle et sémantique quantifiées pour toute `ReconstructibleTheory` |

Le théorème U24 est une non-trivialité relative : pour toute théorie
reconstructible, le modèle booléen satisfait les 60 règles et rend impossible
le jugement fermé `⊢ unitIntro : Empty`. L'obstruction sémantique est consommée
par le théorème générique de correction, puis transportée vers la cible
constituée. Elle n'énonce ni une cohérence absolue indépendante de Lean, ni une
complétude sémantique.

## 5. Critères architecturaux de la couche reconstructive implémentée

### A01 — Autorité commune

La couche fondationnelle possède ses propres modules communs et reste
indépendante de toute spécialisation.

### A02 — Dépendances descendantes

Les modules de théorie générique dépendent seulement de `Foundation` et des
primitives communes requises. Des modules de bridge importent conjointement la
théorie et l'autorité aval concernée pour construire leurs raccords. Les
runtimes, groupings, contrats et interprétations actuels conservent ainsi leur
autonomie générique et ne reçoivent pas directement une dépendance obligatoire
vers `ConstitutiveTheory`.

L'ordre implémenté est :

```text
Foundation
→ Theory.Syntax / Theory.Judgment / Theory.Derivation
→ bridges dédiés vers Runtime, Grouping et Continuation
```

### A03 — Une déclaration, une autorité

Chaque notion générique possède un unique module d'autorité. Les autres
modules utilisent cette déclaration ou fournissent un adaptateur explicite.

### A04 — Interfaces riches avant projections

Les structures riches conservent provenance, indices et témoins. Les
projections minimales sont dérivées et documentent précisément leurs oublis.

### A05 — Théorèmes conditionnels communs

Le noyau démontre les résultats universels depuis des hypothèses génériques.
Les constructions concrètes fournissent séparément les habitants de ces
hypothèses.

### A06 — Tests de refus

Chaque confusion interdite possède un test de refus lorsque Lean peut la
détecter : reconstruction parallèle, import ascendant, perte d'indice,
factorisation injustifiée ou substitution d'un readout au témoin producteur.

### A07 — Audit de portée

Chaque théorème majeur indique :

- les objets quantifiés ;
- les contrats fixés ;
- les hypothèses consommées ;
- les conclusions obtenues ;
- les réciproques établies ;
- les lectures laissées ouvertes.

## 6. Matrices d'état du noyau commun

### 6.1 Matrice historique `K₀`

La table suivante conserve l'état historique qui a précédé le chantier
reconstructif. Elle ne décrit plus à elle seule la couverture actuelle.

| Domaine | Statut du noyau commun | Autorité attendue |
| --- | --- | --- |
| relations positives et histoires | établi | `Foundation`, `Relation`, `Execution` |
| ressources et supports dépendants | établi | `Resources` |
| runtime séquentiel ancien + frais | établi | `Runtime` |
| recherche générique et sous-couches finitaires exécutées | établi avec portées distinctes | `Search` |
| grouping avec sources et reçus de production conservés | établi ; égalité à `image.produce` conditionnelle | `Grouping` |
| contrats de futurs et fidélité opérationnelle, contractuelle et proof-relevant | établi | `Continuation` |
| nécessité représentationnelle dirigée | établi | `Continuation` |
| frontières et régimes obstrués | établi | `Segmented` |
| circularité constitutive conditionnelle | établi | `Perimeter` |
| identité constitutive dirigée et transport d'une détermination | établis ; lois, propriétés universelles ponctuelles et certificat circulaire établis | `Foundation`, `Interpretation` |
| mesures quantitatives aval | établi | `Measure` |
| syntaxe réifiée, contextes et jugements | établi pour la classe finitaire `K₀` | `Theory/Core`, `Theory/Contextual` |
| substitution et métathéorie interne | établi pour `K₀` | `Theory/Contextual` |
| modèles, interprétations et morphismes de théories | établi pour `K₀` | `Theory/Model`, `Theory/Contextual` |
| bridges vers runtime, grouping et continuation | établi pour `K₀` | `TheoryBridge` |
| traduction universelle de `K₀` | établie | `Theory/Construction`, `Theory/Model/ContextualCoverage` |
| préservation, réflexion et conservativité | établies pour la traduction commune de `K₀` ; comparaison nommée de référence limitée au domaine calculé | métathéorie commune et `Reference/FinitaryDependent` |
| couverture infinitaires et cohérences supérieures | à délimiter et construire | extensions génériques |
| bonne formation, réduction et canonicité | bonne formation et réduction établies dans `K₀` ; canonicité générale ouverte | métathéorie interne |
| cohérence ou non-trivialité relative | théorème conditionnel commun et témoin concret `Πβ` établis | modèle et interprétation de référence |
| régime d'univers, tailles et cumulativité éventuelle | régime petit et fixe de `K₀` établi ; extensions ouvertes | `Theory/Class/UniverseRegime` |
| morphismes et composition des théories | établis pour `K₀` | couche modulaire commune |
| régimes logiques explicites | établis pour `K₀` | `Theory/Class/LogicRegime` |
| comparaison avec une fondation de référence | calcul partiel `Πβ` implémenté ; gate du benchmark et couverture globale U28 ouverts | `Reference/FinitaryDependent` |
| autonomie vis-à-vis de la logique hôte | statut relatif `R` explicite ; statut autonome `V` ouvert | métathéorie fondationnelle |

### 6.2 Matrice reconstructive actuelle

| Domaine | Statut | Autorité principale |
| --- | --- | --- |
| globalité prescrite et réalisée | établi | `Foundation/UnaryDeploymentSpecification`, `Runtime/UnaryDeploymentRealization` |
| naturel constitué | établi | `Runtime/ProducedNatural`, `Runtime/ProducedNaturalRecursion` |
| exactitude quantitative | établie | présentations finies, cardinalité et comparaison exacte |
| autorité des projections | établie | `SplitProjection`, `ContractFiberExact`, `RepresentationSufficient` |
| relativité contractuelle | établie | contrats quantité et provenance sur les mêmes histoires |
| grammaire positive générique | établie | `PositiveGrammar`, `FormationTree`, `FormationHistory` |
| reconstruction `K₁ᵖ` | établie | cible non identitaire, round-trips, dérivations, modèles et histoires |
| calcul annoncé de `K₁ᵖ` | établi | 31 formeurs d'objets et 60 règles, dont les fermetures U07 |
| non-trivialité concrète de `K₁ᵖ` | établie relativement à Lean | modèle booléen, obstruction concrète, indérivabilités source et cible |
| compilation de `K₀` | établie | compilation récursive et reçus privés |
| quotients effectifs `K₁ᑫ` | établis dans leur portée | branche quotient |
| univers de Tarski `K₁ᵁ` | établis dans leur portée | branche univers |
| production coinductive `K₁∞` | établie dans sa portée | branche coinductive, 34 formeurs d'objets et 67 règles |
| comparaisons indépendantes | établies pour `K₁ᵖ` et `K₁∞` | références reconstructives dépendante et coinductive |
| intégration terminale | établie | cinq certificats P17 et couverture globale |

### 6.3 Correspondance des critères établis avec le code commun

| Critère | Autorités formelles principales | Portée contrôlée |
| --- | --- | --- |
| C01 | `Relation/Grouping/Traces.lean`, `Relation/Grouping/Rules.lean` | relations et chemins proof-relevant |
| C02 | `Foundation/History.lean`, `Resources/ConstructedSupport.lean`, `Perimeter/FreeConstruction.lean` | indices dépendants produits avant consommation |
| C03 | `Resources/ConstructedSupport.lean`, `Search/Constitutive/OperationalInterface.lean`, `Grouping/Production.lean` | schéma producteur, cible et reçu exact |
| C04 | `Foundation/History.lean`, `Execution/ExecutedRelationalOccurrence.lean` | histoires, occurrences et localisations |
| C05 | `Resources/TypedReferences.lean`, `Resources/ConstructedSupport.lean` | références, ports, supports et extensions |
| C06 | `Foundation/ExactTypeTransport.lean` | deux fonctions et deux lois de retour |
| C07 | `Runtime/Authority.lean` | avance atteinte et décomposition ancien plus frais |
| C08 | `Search/Core/SearchSystem.lean`, `Search/Constitutive/Traversal.lean`, `Search/Code/ClosureSearch.lean` | recherche générale et réalisations finitaires distinctes |
| C09 | `Grouping/Production.lean`, `Grouping/FanGrouping.lean` | occurrence avec reçu, grouping et éventail convergent |
| C10 | `Relation/Grouping/AcceptanceAction.lean`, `Grouping/Dynamics.lean` | action, préservation, transport et cohérence supplémentaire |
| C11 | `Continuation/Behavior.lean`, `Continuation/Execution.lean` | contrat, outcomes et exécutions finies |
| C12 | `Continuation/Minimality.lean` | projection, contrat réduit et exactitude dépendante |
| C13 | `Continuation/ExactSeparation.lean`, `Continuation/RepresentationNecessity.lean` | routes comportementale et dépendante vers la nécessité |
| C14 | `Continuation/ProducedGroupingSeparation.lean`, `Continuation/ProducedGroupingNonFactorization.lean` | séparation indexée par grouping et non-factorisation |
| C15 | `Continuation/ProducedGroupingFamilySeparation.lean`, `Continuation/CountableFutureSeparation.lean`, `Continuation/FiniteMemoryPresentation.lean` | séparation familiale, injection décidable et obstruction finie |
| C16 | `Segmented/ResidualRole.lean`, `Segmented/ResidualBoundary.lean` | détermination et unicité du résidu sous hypothèses explicites |
| C17 | `Segmented/Regime.lean`, `Segmented/ResidualCoupling.lean` | classification et exclusion du même régime |
| C18 | `Perimeter/Presentation.lean`, `Perimeter/ExactPerimeter.lean`, `Perimeter/CircularRefinement.lean`, `Perimeter/BilateralClosure.lean` | quatre étapes distinctes de la circularité constituée |
| C19 | `Foundation/ConstitutiveIdentity.lean`, `Interpretation/ConstitutiveTransport.lean`, `Interpretation/CircularConstitutiveIdentity.lean` | système dirigé libre, action unique sur les déterminations et frontière circulaire |
| C20 | `Semantics/OperationalImage.lean`, `Specification/Circular.lean`, `Specification/Correspondence.lean`, `Interpretation/RegimeExit.lean` | statuts sémantiques et interprétatifs séparés |
| C21 | `Measure/` | lectures quantitatives aval |
| C22 | `ConstitutiveCircularity.lean`, graphe d'imports commun | surface publique et stratification descendante |
| C23 | blocs `AXIOM_AUDIT` des modules communs | dépendances axiomatiques exposées par l'élaboration |
| C24 | `Foundation/UnaryDeploymentSpecification.lean`, `Runtime/UnaryDeploymentRealization.lean` | prescription, génération et réalisation séparées |
| C25 | `Runtime/ProducedNatural.lean`, `Foundation/ExactFiniteCardinality.lean` | quantité produite puis comparée |
| C26 | `Continuation/Reconstruction/GeneralContract.lean`, `Continuation/SplitProjection.lean`, `Continuation/RepresentationSufficiency.lean` | caractérisation constructive des projections scindées dans l’autorité propre à la reconstruction |
| C27 | `Continuation/Reconstruction/HistoricalAdapter.lean`, `TheoryBridge/ProducedNaturalAuthority.lean`, `Continuation/RepresentationNecessity.lean` | raccord exact à l’autorité historique, suffisance et obstruction relatives au contrat |
| C28 | `Foundation/PositiveGrammar.lean`, `Foundation/FormationHistory.lean` | formation positive et provenance privée des prémisses |

## 7. Gates de validation

### Gate F0 — Intégrité du noyau actuel

- inventaire complet des modules communs ;
- lecture des signatures et corps décisifs ;
- absence d'import depuis une spécialisation ;
- stratification descendante ;
- audits axiomatiques ;
- vérification de l'ordre producteur → consommateur.

### Gate F1 — Langage générique des théories

- signatures et règles réifiées ;
- `ConstitutiveTheory` complète, distincte de ses modèles ;
- contextes, termes, jugements et dérivations ;
- portée intrinsèque ou jugement explicite de portée ;
- substitution et lois structurelles ;
- égalités et congruences ;
- sémantique des modèles ;
- régime d'univers et de tailles, avec cumulativité lorsqu'elle appartient à
  `K` ;
- morphismes et composition des théories.

### Gate F2 — Raccord au runtime et au grouping

- représentation positive des dérivations finies par arbre inductif ou graphe
  positivement énuméré avec décisions calculables ;
- théorème de linéarisation pour les dérivations de la classe finitaire ;
- dérivations représentées comme histoires produites ;
- occurrences rattachées aux dérivations exactes ;
- jugements d'égalité constitués dans `Theory` ;
- groupings réalisant les convergences ou normalisations choisies sans définir
  à eux seuls l'égalité interne ;
- contrats de continuation dérivés des objets de la théorie ;
- paquets opérationnels exacts comprenant contrat réduit, transports inverses
  des autorisations, lois de retour et exactitude de `next`, `event` et
  `read` ;
- `ExactRealization` dérivées comme fidélités opérationnelles, contractuelles
  et proof-relevant de readouts déterminés ;
- modèles, interprétations et morphismes conservés comme autorités théoriques
  distinctes.

### Gate F3 — Théorème de représentation

- classe `K` définie ;
- traduction constructive `T ↦ C(T)` ;
- `encode` des dérivations sources ;
- `reflectDerivation` défini sur toute dérivation constitutive dont la conclusion est un
  jugement source encodé ;
- rétraction `reflectDerivation (encodeDerivation d) = d` lorsque la fidélité
  proof-relevant des dérivations est revendiquée ;
- préservation des jugements ;
- réflexion des jugements revendiqués ;
- fidélité des égalités ;
- adéquation des modèles ;
- préservation de la bonne formation et du typage ;
- comparaison avec une fondation de référence.

### Gate F4 — Conservativité et portée

- conservativité relative démontrée ;
- cohérence ou non-trivialité relative démontrée ;
- force logique comparée ;
- primitives reçues identifiées ;
- régimes logiques explicités ;
- portée finitaire, infinitaire et supérieure explicitée ;
- réduction, normalisation et canonicité délimitées selon `K`.

### Gate F5 — Reproductibilité

- compilation complète ;
- audits constructifs ;
- tests positifs et tests de refus ;
- registre scientifique ;
- passages canoniques ;
- audit indépendant de la portée des revendications.

### Application des gates à `K₁ᵖ`

Dans l'arbre de travail du 30 novembre 2026, F0 à F4 et la composante
technique de F5 sont fermés pour la classe exactement définie au §4.1 :

- le build complet termine avec 935 jobs ;
- la stratification valide 760 modules et neuf racines ;
- les frontières d'import valident 109 manifestes ;
- l'audit constructif couvre 1 140 fichiers du noyau et 35 fichiers de
  l'adaptateur `conLeche`, soit 1 175 blocs `AXIOM_AUDIT` ;
- les 197 tests de refus produisent leur diagnostic et leur site attendus ;
- l'inventaire exhaustif examine 72 914 constantes dans 843 modules, avec
  2 249 exceptions générées et aucune exception manuscrite ;
- l'audit de surface publique couvre 1 168 fichiers actifs et quatre
  agrégateurs.

L’intégrité historique est contrôlée séparément : les sources Lean de preuve
et les tests déjà présents dans `main` demeurent byte-identiques. Les
généralisations de continuation et d’histoire de dérivation résident dans des
fichiers nouveaux de la couche reconstructive. L’unique modification Lean
préexistante est l’agrégateur public `ConstitutiveCircularity.lean`, qui expose
les nouveaux modules sans réécrire les autorités historiques.

Cette fermeture est fixée par le commit technique signé
`8630159aa75023c9245f0461ac7545ce8ecba22c`. Le registre canonique enregistre
U07 et U24 contre cette révision ; les statuts de revue restent des données
scientifiques séparées et explicitement suivies.

## 8. Règle de verdict à deux axes

Le verdict annonce d'abord le socle acquis, puis séparément le statut
d'autonomie et le statut de couverture. Aucun niveau de couverture ne déduit à
lui seul un niveau d'autonomie.

### 8.1 Socle acquis

#### Verdict A — Architecture constitutive

Les critères C01 à C28 sont fermés dans leur portée annoncée. Le cadre organise
constructivement la production, l'exécution, le regroupement, la
représentation et les lectures aval.

#### Verdict B — Fondation relative

Le verdict A est acquis et le rapport à la théorie des types de Lean est
explicite. Le cadre constitue une métathéorie relative de la production et de
la représentation mathématiques.

### 8.2 Axe d'autonomie

#### Statut R — Fondation relative à l'hôte

La logique hôte, son noyau de vérification et les primitives reçues sont
explicitement documentés. Les théorèmes fondationnels restent relatifs à cette
autorité.

#### Statut I — Langage interne réifié

Les signatures, règles, jugements et dérivations sont réifiés. Un vérificateur
interne décide ou contrôle positivement les jugements de la classe annoncée,
et sa métathéorie est formalisée dans la logique hôte. Le système reste relatif
au noyau qui vérifie cette formalisation.

#### Statut V — Vérification autonome

Un vérificateur possède une autorité d'exécution et de validation indépendante
du noyau hôte initial. Une comparaison certifiée raccorde ses jugements à la
formalisation de référence. Ce statut demande une livraison et un audit
propres ; il ne résulte pas du seul statut I.

### 8.3 Axe de couverture

#### Verdict C — Fondation générale pour une classe `K`

Les critères U01 à U29 et A01 à A07 sont fermés pour une classe `K` définie,
avec traduction, préservation, réflexion, conservativité et comparaison de
référence. U21 est fermé par l'énoncé explicite du statut R, I ou V ; le verdict
C n'exige pas le statut autonome V.

La première classe fermée est `K₁ᵖ`, définie au §4.1. Elle comprend 29
formeurs syntaxiques, 31 formeurs d'objets, six formes de jugement et 60
familles de règles finitaires calculées. Elle possède une syntaxe et des
dérivations réifiées, des histoires de formation et de dérivation, une
traduction constitutive avec retours, une sémantique de modèles, une
non-trivialité relative concrète et une comparaison indépendante totale sur
cet inventaire. Le résultat technique est donc `I × C` pour cette classe
précisément délimitée. Les extensions quotientées `K₁ᑫ`, à univers `K₁ᵘ` et
coinductives `K₁∞` conservent leurs propres frontières ; leur présence ne les
fait pas entrer automatiquement dans le verdict de `K₁ᵖ`.

#### Verdict D — Fondation pour toutes les mathématiques visées

Le verdict C couvre une classe `K` dont la définition contient effectivement
toutes les formes mathématiques revendiquées. Une traduction de référence
établit cette couverture indépendamment du simple choix de `K`. Le théorème de
couverture fixe la portée exacte du mot « toutes ».

### 8.4 Forme du verdict complet

Le résultat final est un couple :

```text
statut d'autonomie × statut de couverture
```

Par exemple, `I × C` désigne un langage interne réifié, encore relatif à son
noyau hôte, et une couverture démontrée pour une classe `K`. Le passage à
`V × C` demande uniquement la fermeture autonome ; l'extension vers `I × D`
demande uniquement le théorème de couverture plus large.

Pour l'état technique décrit ici, le verdict applicable est `I × C` pour
`K₁ᵖ`. Le statut V, le verdict D et la publication scientifique ne sont pas
revendiqués.

## 9. Protocole d'étude sans instances

Pour chaque module commun, l'audit enregistre :

1. les types reçus ;
2. les données positivement construites ;
3. les indices dépendants ;
4. les preuves réellement consommées ;
5. les projections et leurs oublis ;
6. les transports et leur direction ;
7. les lois de retour disponibles ;
8. les hypothèses conditionnelles ;
9. les mesures aval ;
10. les imports et consommateurs ;
11. les axiomes rapportés par Lean ;
12. la portée exacte du résultat.

L'étude produit ensuite une matrice critère → déclarations formelles. Un
critère reçoit le statut « établi » lorsque des déclarations communes le
ferment constructivement. Un critère reçoit le statut « à construire » lorsque
le noyau fournit seulement ses composants ou une spécialisation plus étroite.

## Conclusion

Le noyau commun ne décrit plus seulement l'ordre constitutif : il construit
des globalités, des quantités, des grammaires positives, des objets, des
jugements, des dérivations, des histoires, des modèles et des projections dont
la provenance reste explicite. `K₀` demeure le socle historique ; il est
désormais compilé dans une classe reconstructive strictement spécifiée.

Pour `K₁ᵖ`, le dépôt réifie 29 formeurs syntaxiques, 31 formeurs d'objets, six
formes de jugement et 60 familles de règles. Il établit les transports source
→ cible et les retours correspondants, la reconstruction des dérivations, leur
formation positive, leur exécution historique, leur interprétation dans des
modèles et leur comparaison avec une référence indépendante portant sur le
même inventaire.

La non-trivialité U24 est concrète et relative à Lean. Le modèle booléen
satisfait les 60 règles génériques ; l'obstruction `BooleanTyping true false`
réfute un jugement déterminé ; les théorèmes d'indérivabilité source et cible
consomment cette obstruction sémantique. Ce résultat n'est ni une simple
inégalité syntaxique ni une affirmation absolue de cohérence détachée de la
logique hôte.

Le verdict technique est donc `I × C` pour la classe exacte `K₁ᵖ`. Il ne
revendique ni un vérificateur autonome V, ni une couverture D de toutes les
mathématiques, ni la complétude sémantique générale, ni la normalisation ou la
canonicité de toutes les extensions. Les couches quotientée `K₁ᑫ`, à univers
`K₁ᵘ` et coinductive `K₁∞` restent des extensions séparées avec leurs propres
obligations.

Enfin, la fermeture technique et l’enregistrement scientifique restent deux
actes distincts. Le code et ses contrôles ferment les gates annoncés ; le
commit technique signé et les entrées canoniques du registre fixent cette
révision. Les statuts de revue conservent séparément l’état effectif des
lectures scientifiques.
