# Théorie constitutive du latent — exposé autonome

## Statut et périmètre

Ce document expose la théorie constitutive du latent indépendamment de toute
architecture d’apprentissage particulière. Il est dérivé d’un document
historique qui conserve le raccord avec une instance neurale et qui demeure
hors du périmètre strict de cette publication.

Le présent texte possède un périmètre plus strict. Il décrit uniquement :

- le contrat comportemental qui constitue les distinctions ;
- la mémoire comportementale exacte et minimale lorsqu’une présentation des
  classes de futurs et une présentation exacte compatible des admissions sont
  fournies ;
- le latent comme raffinement calculatoire de cette mémoire ;
- la portée positive des latents atteignables ;
- les factorisations observationnelle et dynamique ;
- le raccord à l’autorité reconstructive générique et aux présentations
  effectives de quotients ;
- les transformations fidèles et les morphismes dynamiques ;
- la persistance constitutive de la mémoire le long des histoires de
  morphismes dynamiques effectivement produites ;
- la fermeture finie constructive lorsqu’un porteur fini est fourni ;
- le raccord générique aux productions et au grouping ;
- les conséquences de cette architecture pour la géométrie et la
  localisation.

Il ne fixe aucun réseau, aucune fonction de perte, aucun poids, aucun jeu de
données, aucun exécutable et aucun protocole d’entraînement. Une réalisation
concrète vient en aval et doit fournir les ressources requises par les
interfaces génériques ; elle ne constitue pas la théorie.

L’existence de la mémoire exacte et minimale n’est pas déduite d’un contrat
arbitraire. Elle exige positivement deux ressources compatibles : une
présentation comportementale des classes de futurs et une présentation exacte
des types d’admission. Le noyau détermine ce qui suit lorsque ces ressources
existent ; il ne prétend pas les fabriquer pour tout contrat.

Les énoncés présentés comme réalisés renvoient aux modules Lean du noyau
commun. Les lectures géométriques et catégoriques qui dépassent ces types sont
explicitement signalées comme des conséquences ou des critères de recherche,
et non comme des théorèmes Lean déjà compilés.

Le raccord qui formule l’alignement comme réalisation exacte, en expose la
branche proof-relevant et ferme son cas fini est présenté séparément dans
[Alignement constitutif exact](alignement-constitutif-exact.fr.md).

## 1. Thèse centrale

Une représentation latente n’acquiert pas son autorité parce qu’elle est
compacte, prédictive, stable, géométriquement régulière ou obtenue par
apprentissage. Son autorité provient d’un contrat indépendant qui détermine
ce que les continuations finies permettent d’observer.

Lorsqu’une présentation des classes de futurs et une présentation exacte
compatible des admissions sont fournies, elles constituent une mémoire
comportementale exacte et minimale. Le latent vient ensuite comme un
raffinement calculatoire de cette mémoire.

Le latent brut peut :

- changer de coordonnées ;
- contenir des détails qui n’affectent aucun futur contractuel ;
- comporter plusieurs états distincts représentant le même comportement ;
- évoluer à l’intérieur d’une même fibre comportementale ;
- recevoir plusieurs géométries compatibles avec le même contrat.

Une transformation fidèle ne peut cependant pas fusionner deux distinctions
que le contrat rend nécessaires.

La thèse peut être résumée ainsi :

> Les détails internes du latent restent libres à l’intérieur des fibres de
> la mémoire contractuelle ; la séparation entre fibres demeure nécessaire à
> travers toute transformation fidèle.

Cette thèse est relationnelle. Elle ne cherche ni un porteur latent absolu ni
une géométrie universelle. Elle fixe ce qui doit être conservé lorsque des
porteurs, des coordonnées ou des mécanismes de calcul différents réalisent le
même contrat.

## 2. Ordre constitutif de la théorie

L’ordre des dépendances est une partie de la théorie. Il ne s’agit pas d’une
convention de présentation.

La fondation comportementale suit l’ordre :

```text
Continuation.Contract
→ Continuation.Behavior
→ Continuation.FiniteBasis
→ Continuation.Signature
→ Continuation.Minimality
→ Continuation.ExactSeparation
```

La branche opérationnelle suit indépendamment :

```text
Runtime
→ Grouping
→ Grouping.Production
```

Les deux branches ne se rejoignent qu’après la production effective de leurs
ressources :

```text
Grouping.Production
+ Continuation.Execution
+ Continuation.ExactSeparation
→ Continuation.ProducedGroupingSeparation
```

Le noyau latent se construit ensuite à partir de la fondation
comportementale :

```text
contrat futur
→ couverture des sources
→ portée des latents atteignables
→ raffinement latent
→ exactitude des rollouts
→ transformations fidèles
→ morphismes dynamiques
→ histoires produites
→ persistance constitutive
→ fermeture finie éventuelle
```

Cet ordre est partiel. Deux branches sans chemin d’import entre elles restent
indépendantes. Leur rencontre ultérieure n’autorise pas à déplacer une donnée
aval dans la fondation.

Pour chaque passage, quatre questions doivent rester séparées :

1. qu’est-ce qui indexe le type ?
2. quelle donnée est effectivement construite ?
3. quelle preuve consomme cette donnée ?
4. quelle information la projection ou le transport peut-il oublier ?

Une ressource stockée mais jamais consommée ne constitue pas une dépendance
exécutée. Une sortie reconstruite indépendamment ne remplace pas la sortie
produite en amont.

## 3. Contrat futur et comportement complet

Le module
[Continuation.Behavior](../../ConstitutiveCircularity/Continuation/Behavior.lean)
définit un `FutureContract` comportant :

```text
next     : Source → Input → Source
event    : Source → Input → Event
read     : Source → Observation
Allow    : Source → Input → Type
decision : témoin de Allow ou réfutation
```

Le contrat est total. Une entrée refusée possède encore un résultat
contractuel déterminé ; le refus fait partie de l’observation au lieu de
laisser la transition indéfinie.

Pour toute liste finie d’entrées, `Outcome` conserve :

- la lecture initiale ;
- le verdict booléen d’admission ;
- l’événement produit ;
- la continuation calculée ;
- la lecture terminale.

Deux sources sont `FutureEquivalent` lorsque tous leurs outcomes finis sont
égaux.

Cette équivalence n’est pas une ressemblance heuristique. Elle quantifie sur
toutes les continuations finies du contrat et elle conserve :

- les lectures ;
- les verdicts d’admission ;
- les événements ;
- la stabilité après une même entrée ;
- un transport calculable d’un témoin d’admission vers l’autre source.

Ce dernier transport provient de l’égalité des verdicts et de la décision
d’admission. Il ne porte pas encore les deux lois de retour point par point
d’un `ExactTypeTransport`. Cette obligation plus forte appartient aux
réalisations exactes.

Le module
[Continuation.FiniteBasis](../../ConstitutiveCircularity/Continuation/FiniteBasis.lean)
définit aussi `FutureSeparator` comme une expérience finie qui produit deux
outcomes différents. Il constitue une donnée positive de séparation : il ne
se contente pas d’affirmer abstraitement que deux sources ne sont pas
équivalentes.

## 4. Présentation finie des futurs

Le module
[Continuation.FiniteBasis](../../ConstitutiveCircularity/Continuation/FiniteBasis.lean)
définit une `FiniteFutureBasis` : une liste finie de tests accompagnée d’une
preuve que l’accord sur ces tests implique l’accord sur tous les futurs.

Le module
[Continuation.Signature](../../ConstitutiveCircularity/Continuation/Signature.lean)
évalue effectivement ces tests et construit `producedSignature`.

Lorsque la base est complète :

```text
producedSignature(left) = producedSignature(right)
↔ FutureEquivalent(left, right)
```

La finitude n’est donc pas supposée depuis une borne empirique. Elle est
fournie par une liste de tests et une preuve constructive de complétude.

Une présentation finie peut être utilisée pour construire une clé
comportementale canonique. Cette clé ne précède pas les tests qui la
constituent et ne peut pas être injectée comme information cachée dans une
entrée latente.

## 5. Réalisation exacte et nécessité des distinctions

Le module
[Continuation.Minimality](../../ConstitutiveCircularity/Continuation/Minimality.lean)
définit une `ExactRealization` composée de :

- un type de mémoire réduite ;
- un contrat réduit sur cette mémoire ;
- une projection de la source vers la mémoire ;
- l’exactitude de la transition ;
- l’exactitude des événements ;
- l’exactitude des lectures ;
- des transports aller-retour exacts des types d’admission, avec leurs lois
  de retour point par point.

Toute collision de mémoire implique l’équivalence future :

```text
project(left) = project(right)
→ FutureEquivalent(left, right)
```

Le module
[Continuation.ExactSeparation](../../ConstitutiveCircularity/Continuation/ExactSeparation.lean)
en fournit la contraposée constructive :

```text
¬ FutureEquivalent(left, right)
→ project(left) ≠ project(right)
```

Ainsi, une distinction produite par une continuation finie demeure nécessaire
dans toute réalisation exacte du contrat.

Une réalisation exacte peut néanmoins conserver davantage de distinctions
que le contrat. L’exactitude n’est pas encore la minimalité.

## 6. Mémoire comportementale minimale

Une projection `q : Source → Memory` est comportementalement minimale lorsque
ses fibres coïncident exactement avec les classes de futurs :

```text
q(left) = q(right)
↔ FutureEquivalent(left, right)
```

La direction de gauche vers la droite provient de `ExactRealization`. La
direction inverse exige une construction supplémentaire de la mémoire.

Les modules :

- [BehavioralPresentation](../../ConstitutiveCircularity/Latent/BehavioralPresentation.lean) ;
- [AdmissionPresentation](../../ConstitutiveCircularity/Latent/AdmissionPresentation.lean) ;
- [BehavioralMinimality](../../ConstitutiveCircularity/Latent/BehavioralMinimality.lean)

séparent trois ressources :

1. une présentation positive des classes de futurs ;
2. une présentation canonique et exacte des types d’admission ;
3. la réunion de ces présentations avec une réalisation exacte dont les fibres
   sont exactement comportementales.

Cette séparation est nécessaire parce que l’égalité des outcomes compare le
verdict booléen d’admission, tandis qu’une réalisation exacte transporte le
type complet des témoins `Allow`.

Deux sources peuvent avoir le même verdict booléen tout en portant des types
d’admission non isomorphes. Par exemple :

```text
Allow(left, input)  = Unit
Allow(right, input) = Bool
```

Les deux entrées sont admises, mais aucun `ExactTypeTransport Unit Bool` ne
peut satisfaire des lois de retour exactes. La minimalité comportementale ne
doit donc jamais effacer la structure des admissions.

## 7. Les quatre niveaux du latent

La théorie distingue quatre niveaux :

```text
CoveredSource ── source ──→ Source
                              ↓ modelInput
Entrée déterministe
    ↓ encode
Latent
    ↓ abstract
Mémoire comportementale
```

La projection contractuelle est :

```text
q : Source → Memory
```

La couverture est une famille positive :

```text
Covered : Source → Type

structure CoveredSource where
  source   : Source
  evidence : Covered source
```

Elle ne doit pas être remplacée par un prédicat propositionnel lorsque la
construction aval doit consommer le témoin.

Le module
[Coverage](../../ConstitutiveCircularity/Latent/Coverage.lean) construit la
transition couverte :

```text
nextCovered : CoveredSource → Input → CoveredSource

nextCovered_exact :
  (nextCovered covered input).source
  = contract.next covered.source input
```

L’entrée déterministe dépend de la source seule :

```text
modelInput : Source → ModelInput
```

Elle ne reçoit pas le champ `evidence`. Un témoin de couverture ne peut donc
pas devenir un canal auxiliaire vers l’encodeur.

Les fonctions latentes sont :

```text
encode   : ModelInput → Latent
predict  : Latent → Input → Latent
abstract : Latent → Memory
```

La loi initiale exigée est :

```text
abstract(encode(modelInput(covered.source)))
= q(covered.source)
```

Le contrat réduit fournit :

```text
reduced.next : Memory → Input → Memory
```

La loi dynamique exigée sur la portée atteignable est :

```text
abstract(predict(z, input))
= reduced.next(abstract(z), input)
```

## 8. Le latent brut comme raffinement

La théorie n’exige pas :

```text
encode(modelInput(next(source, input)))
= predict(encode(modelInput(source)), input)
```

Cette égalité du latent brut serait trop forte. Deux calculs peuvent produire
des latents distincts tout en représentant exactement la même mémoire.

La loi nécessaire porte après abstraction :

```text
abstract(encode(modelInput(next(source, input))))
= abstract(predict(encode(modelInput(source)), input))
= reduced.next(q(source), input)
```

Le module
[Refinement](../../ConstitutiveCircularity/Latent/Refinement.lean) formalise ce
raffinement. Le latent n’est donc ni identifié à la mémoire minimale ni
autorisé à la contredire. Il est un espace de calcul au-dessus d’elle.

Cette structure est une semi-conjugaison sur la portée atteignable :

```text
Latent --predict--> Latent
  |                  |
abstract          abstract
  |                  |
  v                  v
Memory --next-----> Memory
```

## 9. Portée positive des latents atteignables

Le module
[Reachability](../../ConstitutiveCircularity/Latent/Reachability.lean) définit
`ReachableLatent` comme une famille inductive en `Type` :

```text
seed : (covered : CoveredSource)
       → ReachableLatent(encode(modelInput(covered.source)))

step : ReachableLatent(z)
       → (input : Input)
       → ReachableLatent(predict(z, input))
```

Cette famille est la plus petite fermeture contenant les graines réellement
produites par l’encodeur et stable sous le prédicteur.

Elle conserve le chemin de construction de chaque latent. Elle ne peut pas
être remplacée par :

- un booléen d’appartenance ;
- un ensemble fourni sans provenance ;
- une profondeur maximale choisie ;
- une reconstruction indépendante des sorties de `encode` et `predict`.

Le module
[ReachableRepresentation](../../ConstitutiveCircularity/Latent/ReachableRepresentation.lean)
associe à tout latent atteignable une source terminale effectivement construite
dont la projection contractuelle est son abstraction.

## 10. Exactitude des rollouts

Le module [Rollout](../../ConstitutiveCircularity/Latent/Rollout.lean) étend la
semi-conjugaison à toute liste finie d’entrées.

Pour tout latent atteignable `z` et toute liste finie `inputs` :

```text
abstract(run predict z inputs)
= run reduced.next (abstract z) inputs
```

La preuve consomme à chaque étape :

- le témoin d’atteignabilité courant ;
- la loi exacte du prédicteur ;
- le témoin produit par `ReachableLatent.step`.

Depuis une source couverte :

```text
abstract(
  run predict
    (encode(modelInput(covered.source)))
    inputs)
= q(run contract.next covered.source inputs)
```

Les événements, lectures et admissions ne deviennent exacts qu’en traversant
`abstract` et la mémoire contractuelle. Le latent brut ne reçoit pas
directement une autorité que la preuve n’a pas construite.

Le module
[DirectHorizon](../../ConstitutiveCircularity/Latent/DirectHorizon.lean) exige
en outre que tout prédicteur direct multi-horizon revendiqué soit égal à
l’itération certifiée du prédicteur à un pas.

## 11. Suffisance de l’entrée

Sur la portée couverte, le déterminisme de l’encodeur impose une condition
nécessaire. Pour
`left right : CoveredSource coverage` :

```text
modelInput(left.source) = modelInput(right.source)
→ q(left.source) = q(right.source)
```

Sa contraposée est une obstruction constructive :

```text
q(left.source) ≠ q(right.source)
→ modelInput(left.source) ≠ modelInput(right.source)
```

Si deux sources couvertes et contractuellement séparées produisent exactement
la même entrée, aucun encodeur déterministe ne peut satisfaire la loi
initiale.

Le module
[ModelInputSufficiency](../../ConstitutiveCircularity/Latent/ModelInputSufficiency.lean)
formalise cette nécessité. La théorie n’impose pas le contenu concret de
l’entrée ; elle impose qu’il soit suffisant pour toutes les distinctions que
la projection `q` doit préserver sur les sources couvertes.

Une couverture globale permet d’appliquer cette conclusion à toute source en
fournissant pour chacune son témoin de couverture. Un témoin d’image isolé ne
produit pas cette extension globale, et les seules lois présentées ici ne
permettent aucune conclusion sur une source arbitraire non couverte.

Cette condition est antérieure à toute mesure de performance. Aucun taux
empirique ne peut réparer une collision définitionnelle de l’entrée.

## 12. Factorisation observationnelle

Pour une base finie, toute `ExactRealization` permet d’évaluer les tests
directement dans son contrat réduit :

```text
signatureOfMemory(memory)
= evaluateTests(realization.reduced, basis.tests, memory)
```

Le module
[ObservationalFactorization](../../ConstitutiveCircularity/Latent/ObservationalFactorization.lean)
construit cette fonction et prouve :

```text
signatureOfMemory(realization.project(source))
= producedSignature(basis, source)
```

Aucun représentant de la fibre n’est choisi. La signature est calculée dans
le contrat réduit.

Sous `PositiveCoverage`, toute fonction candidate qui restitue la signature
produite sur les projections sources coïncide point par point avec cette
factorisation sur toute mémoire.

Cette égalité observationnelle ne constitue pas encore un morphisme
dynamique. Elle ne fournit pas automatiquement :

- une transition calculable sur les signatures ;
- la commutation avec la transition réduite ;
- la conservation des événements et lectures ;
- les transports exacts des admissions.

## 13. Factorisation dynamique

Une `SignatureDynamics` fournit positivement la transition manquante sur les
signatures. Elle n’est pas dérivée d’une `ExactRealization` seule.

Le module
[DynamicFactorization](../../ConstitutiveCircularity/Latent/DynamicFactorization.lean)
construit ensuite deux portées :

- `CoveredDynamicFactorization`, globale lorsque chaque mémoire possède un
  représentant positif ;
- `ImageDynamicFactorization`, restreinte aux mémoires munies de leur témoin
  d’image couverte.

Dans les deux cas, le morphisme conserve :

- la transition ;
- les événements ;
- les lectures ;
- les transports exacts des admissions ;
- les verdicts d’admission ;
- tous les outcomes finis.

Le résultat est conditionnel à une `DynamicFactorization` positivement
fournie. Le noyau générique construit le morphisme lorsqu’il reçoit cette
ressource ; il ne prétend pas produire gratuitement une dynamique de
signatures depuis une égalité observationnelle.

Les versions globale et sur image restent deux interfaces spécialisées. Leur
réunion future sous une structure unique de morphisme dynamique serait une
réorganisation du code, pas un nouveau fondement théorique.

## 14. Équivalence et projection des mémoires

Deux mémoires minimales couvertes du même contrat ne doivent pas recevoir une
équivalence comme hypothèse opaque.

Le module
[CoveredExactMemory](../../ConstitutiveCircularity/Latent/CoveredExactMemory.lean)
fournit positivement un représentant couvert de chaque mémoire :

```text
coverMemory : (memory : Memory)
              → Σ covered : CoveredSource,
                  q(covered.source) = memory
```

Le module
[CoveredContractMemory](../../ConstitutiveCircularity/Latent/CoveredContractMemory.lean)
réunit cette couverture avec la minimalité comportementale.

Le module
[ContractMemoryEquivalence](../../ConstitutiveCircularity/Latent/ContractMemoryEquivalence.lean)
construit les applications :

```text
forward(memory₁)
= q₂(representative₁(memory₁).source)

backward(memory₂)
= q₁(representative₂(memory₂).source)
```

Les lois de retour, la commutation dynamique et les transports d’admission
sont dérivés des deux réalisations exactes et de leurs représentants positifs.

Les applications sont fonctionnellement canoniques : toute application qui
commute avec les projections sources coïncide point par point avec
l’application construite. Les lois d’identité et de composition en découlent
sur les applications porteuses.

L’unicité ne prétend pas identifier toutes les structures de preuve ni tous
les `ExactTypeTransport`. Elle fixe l’application de mémoire déterminée par les
fibres comportementales.

Si la couverture n’existe que sur l’image des sources, le module
[ContractMemoryEquivalenceOnImage](../../ConstitutiveCircularity/Latent/ContractMemoryEquivalenceOnImage.lean)
restreint explicitement les lois à cette image. Aucune conclusion globale
n’est étendue aux mémoires sans témoin.

Une mémoire exacte plus fine se projette vers la mémoire minimale par
[ContractMemoryProjection](../../ConstitutiveCircularity/Latent/ContractMemoryProjection.lean).
La projection choisit positivement un représentant de la mémoire fine puis
applique `q`. L’exactitude de la mémoire fine et la minimalité de `q` assurent
l’indépendance comportementale du représentant.

La variante
[ContractMemoryProjectionOnImage](../../ConstitutiveCircularity/Latent/ContractMemoryProjectionOnImage.lean)
porte la même construction uniquement sur les valeurs effectivement munies
d’un témoin d’image.

## 14 bis. Raccord fondationnel et quotient effectif

Le raccord fondationnel réalisé distingue trois niveaux qui ne doivent pas
être confondus.

Premièrement,
[EffectiveProjectionQuotient](../../ConstitutiveCircularity/Continuation/EffectiveProjectionQuotient.lean)
définit, en amont du latent, la relation positive de fibre d’une projection :

```text
ProjectionFiberRelation project left right
≔ donnée de l’égalité project(left) = project(right)
```

Une `SplitProjection project` fournit alors une
`EffectiveQuotientPresentation` dont la normalisation est exactement
`project`. Le représentant et sa loi de normalisation sont consommés depuis
la section reçue ; ils ne sont pas choisis pendant la factorisation.

Deuxièmement,
[EffectiveRealizationQuotient](../../ConstitutiveCircularity/Latent/EffectiveRealizationQuotient.lean)
convertit une seule fois `CoveredExactMemory.coverMemory` en
`SplitProjection`, puis spécialise la construction générique précédente.
[EffectiveBehavioralQuotient](../../ConstitutiveCircularity/Latent/EffectiveBehavioralQuotient.lean)
spécialise cette présentation à la mémoire comportementale. Sa relation
positive et `FutureEquivalent` se déterminent dans les deux directions, avec
leurs lois de retour. La mémoire minimale couverte est donc une présentation
effective des classes comportementales, pas seulement une fonction
séparatrice.

Troisièmement,
[HistoricalExactnessAdapter](../../ConstitutiveCircularity/Continuation/Reconstruction/HistoricalExactnessAdapter.lean)
réutilise champ par champ la réalisation historique dans le contrat
reconstructif, transporte les équivalences futures dans les deux directions
et convertit les séparateurs d’admission. Il conserve explicitement la
frontière d’univers : une nécessité historique quantifiée dans son univers ne
devient pas, par simple transport, une nécessité pour un porteur placé dans un
univers arbitraire. Cette dernière est reconstruite depuis le séparateur
positif converti.

[FoundationAdapter](../../ConstitutiveCircularity/Latent/FoundationAdapter.lean)
en déduit la `RepresentationSufficient` de la projection comportementale.
[FoundationCompatibility](../../ConstitutiveCircularity/Latent/FoundationCompatibility.lean)
construit alors les `AdmissibleIdentification`, fait descendre les applications
invariantes par `ClassInvariantMap.descend`, et consomme l’unicité ponctuelle
de `PointwiseQuotientFactorization.uniqueAt`. Les cartes obtenues sont
raccordées aux applications déjà construites par
`ContractMemoryEquivalence` et `ContractMemoryProjection`, dont les théorèmes
`forward_unique`, `backward_unique` et `forget_unique` restent les autorités
latentes.

La portée sur image reste séparée.
[FoundationCompatibilityOnImage](../../ConstitutiveCircularity/Latent/FoundationCompatibilityOnImage.lean)
consomme les `MemoryImageWitness` effectivement fournis. Il raccorde les
équivalences, projections et outcomes dynamiques sur cette image sans
construire de `SplitProjection` ni de quotient effectif global. Un témoin pour
une valeur de mémoire ne devient jamais une section de tout le porteur.

Le résultat formalisé est une présentation effective, une descente canonique
et une unicité ponctuelle. Il ne revendique pas encore une propriété
universelle catégorique : aucune catégorie de réalisations ni localisation
n’est nécessaire au raccord réalisé.

## 15. Abstraction contractuelle commune

Deux raffinements latents peuvent se comparer de deux manières légitimes :

1. leurs mémoires minimales couvertes sont exactement équivalentes ;
2. leurs mémoires exactes plus fines se projettent vers une même mémoire
   comportementale minimale.

Les modules :

- [EquivalentContractAbstraction](../../ConstitutiveCircularity/Latent/EquivalentContractAbstraction.lean) ;
- [ProjectedContractAbstraction](../../ConstitutiveCircularity/Latent/ProjectedContractAbstraction.lean) ;
- [ContractAbstraction](../../ConstitutiveCircularity/Latent/ContractAbstraction.lean)

construisent ces deux voies puis conservent leur provenance dans une somme
étiquetée :

```text
inductive ContractAbstraction
| equivalent : EquivalentContractAbstraction → ContractAbstraction
| projected  : ProjectedContractAbstraction  → ContractAbstraction
```

Aucune transformation ne doit recevoir simultanément les deux voies comme
hypothèses. Aucune troisième abstraction opaque n’est admise.

L’élimination fournit une mémoire minimale commune `CommonMemory` et deux
applications :

```text
toContract₁ : Memory₁ → CommonMemory
toContract₂ : Memory₂ → CommonMemory
```

La comparaison porte alors sur :

```text
toContract₁(abstract₁(z₁))
toContract₂(abstract₂(z₂))
```

et non sur une égalité arbitraire des porteurs latents.

## 16. Transformations fidèles

Le module
[Transformation](../../ConstitutiveCircularity/Latent/Transformation.lean)
définit une transformation `f : Latent₁ → Latent₂` fidèle relativement à une
abstraction contractuelle commune.

Elle doit conserver :

```text
Reachable₁(z) → Reachable₂(f(z))
```

et :

```text
contractAbstract₂(f(z))
= contractAbstract₁(z)
```

pour tout latent atteignable.

Il en découle :

```text
contractAbstract₁(left) ≠ contractAbstract₁(right)
→ f(left) ≠ f(right)
```

Une transformation fidèle peut fusionner des latents distincts d’une même
fibre contractuelle. Elle ne peut pas fusionner deux fibres contractuelles
distinctes.

Le module
[TransformationNecessity](../../ConstitutiveCircularity/Latent/TransformationNecessity.lean)
raccorde cette nécessité aux séparations produites par les sources et aux
rollouts effectivement construits.

Le module
[TransformationAlgebra](../../ConstitutiveCircularity/Latent/TransformationAlgebra.lean)
construit l’identité et la composition sur des vues atteignables certifiées.
Ces vues conservent, pour chaque latent atteignable, un témoin positif de son
image dans la mémoire comportementale.

## 17. Morphismes dynamiques stricts

La fidélité contractuelle n’exige pas l’égalité des calculs bruts. Lorsqu’une
application doit également transporter les entrées et commuter avec la
dynamique latente, une structure plus forte est nécessaire.

Le module
[DynamicTransformation](../../ConstitutiveCircularity/Latent/DynamicTransformation.lean)
ajoute :

- une fonction calculable `inputMap` entre les types d’entrée ;
- sa commutation avec `modelInput` ;
- l’égalité des graines encodées après transport ;
- la commutation du prédicteur sur tout latent atteignable.

Les lois sont :

```text
inputMap(modelInput₁(source))
= modelInput₂(source)

f(encode₁(modelInput₁(covered.source)))
= encode₂(inputMap(modelInput₁(covered.source)))

f(predict₁(z, input))
= predict₂(f(z), input)
```

L’induction donne la commutation de tout rollout fini.

L’identité, la composition, les unités et l’associativité sont construites
point par point pour :

- les transformations latentes ;
- les fonctions d’entrée ;
- les états terminaux des rollouts finis transportés.

La théorie distingue donc :

- une transformation comportementale qui préserve l’abstraction ;
- un morphisme dynamique strict qui préserve aussi les calculs produits.

Le second est plus fort et ne doit pas être exigé lorsque seule la fidélité
contractuelle est nécessaire.

### 17.1 Persistance constitutive de la détermination contractuelle

Les transformations dynamiques possèdent désormais une action explicite dans
la fondation de l’identité dirigée. Le module
[ConstitutivePersistence](../../ConstitutiveCircularity/Latent/ConstitutivePersistence.lean)
prend comme états des nœuds latents hétérogènes, comme générateurs les
`DynamicTransformation`, et comme passages leurs histoires finies ordonnées.

Une réalisation est indexée par la mémoire comportementale qu’elle réalise et
conserve trois données dans leur ordre constitutif : le latent, son témoin
`ReachableLatent` dans `Type`, puis l’exactitude de son abstraction. L’action
d’un pas calcule la cible par la transformation reçue, transporte le témoin
d’atteignabilité par `faithful.reachable` et conserve la mémoire en consommant
`faithful.contract_exact`. L’action d’une histoire répète cette production ;
elle ne choisit aucun représentant cible indépendant.

La persistance est la donnée positive suivante :

```text
réalisation source d’une mémoire
+ histoire produite de transformations dynamiques
+ cible calculée par l’action de cette histoire
+ égalité exacte entre cette action et la cible
```

Les graines et rollouts calculés par la dynamique cible sont ensuite raccordés
à cette cible par `seed_target_exact` et `run_from_source_exact`. La
composition générique consomme la réalisation intermédiaire produite par le
premier passage. `composedConstitutiveLatentPersistence_passage_exact` et
`composedConstitutiveLatentPersistence_carry_append` établissent l'accord
canonique avec `History.append`. Le théorème plus fort
`composedConstitutiveLatentPersistence_target_exact` reçoit des réalisations
intermédiaire et terminale explicites ainsi que les deux persistances ; il
consomme leurs `targetExact` et les deux équations de passage pour atteindre la
cible fournie. Aucun pas n’est effacé et aucune cible n'est recalculée à la
place de celle reçue.

Une `PersistentLatentRunTarget` reçoit une réalisation cible, la persistance
qui prétend la produire et l’égalité entre son passage et le pas dynamique
attendu. Son théorème `target_run_exact` consomme d’abord
`persistence.targetExact`, puis `passageExact`, avant d’utiliser
`run_from_source_exact`. Une cible arbitraire appartenant à la bonne fibre ne
peut donc pas se substituer au rollout effectivement produit.

Le module terminal
[ConstitutivePersistenceAlignment](../../ConstitutiveCircularity/Latent/ConstitutivePersistenceAlignment.lean)
relie cette production aux séparateurs futurs et aux séparateurs d’admission.
Il reçoit deux `PersistentLatentRunTarget`, obtient leurs rollouts cibles en
consommant leur persistance et leur passage exact, puis applique les théorèmes
de séparation existants aux rollouts ainsi obtenus. Deux mémoires
contractuelles séparées ne peuvent donc pas partager les cibles certifiées de
ces passages produits.

Cette frontière reste exactement relative à la mémoire. L’instance finie
conserve comme résultat positif la fusion possible de phases cachées dans une
même fibre, tout en séparant les fibres distinctes. Elle rejette aussi le
passage dynamique inverse aligné. Plus généralement, une histoire contenant
un pas générateur ne se contracte pas en l’histoire vide par concaténation :
la persistance est dirigée, sans symétrie ajoutée.

La distinction entre les niveaux est maintenant formalisée :

| Niveau | Ressource conservée |
| --- | --- |
| coexistence | deux réalisations seulement |
| fidélité | mémoire contractuelle commune |
| dynamique stricte | calculs de graines, prédictions et rollouts |
| histoire | ordre et provenance des pas produits |
| persistance | cible effectivement calculée pour la même détermination |
| frontière | impossibilité d’identifier les déterminations séparées |

Ce raccord n’instancie aucun modèle appris. Il fournit l’interface autonome
qu’une telle instance doit réaliser positivement.

## 18. Fermeture finie constructive

La théorie générale n’exige pas que le latent soit fini. Lorsqu’une
présentation finie est fournie, la fermeture atteignable peut être calculée et
certifiée.

Les ressources requises sont :

- une égalité décidable sur le latent ;
- un codage injectif dans `Fin capacity` ;
- une liste complète et sans doublon des entrées de transition ;
- une liste complète et sans doublon des entrées couvertes ;
- une provenance positive de chaque entrée énumérée ;
- des fonctions `encode` et `predict` déterministes.

Le module
[FiniteModelInputs](../../ConstitutiveCircularity/Latent/FiniteModelInputs.lean)
fournit la complétude, l’absence de doublons et la provenance des entrées.

Le module
[FiniteCarrier](../../ConstitutiveCircularity/Latent/FiniteCarrier.lean)
fournit la capacité finie sans exiger l’énumération du porteur latent ambiant.

Le module
[FiniteClosure](../../ConstitutiveCircularity/Latent/FiniteClosure.lean)
exécute une liste de travail composée de :

```text
processed : latents déjà développés
pending   : latents atteignables restant à développer
```

Chaque entrée conserve son témoin `ReachableLatent`. L’état maintient :

- l’absence de doublons ;
- la disjonction entre `processed` et `pending` ;
- l’égalité de `seen` avec leur concaténation ;
- la fermeture de chaque latent traité sous toutes les entrées de transition.

Une étape retire la tête de `pending`, calcule toutes ses prédictions,
élimine les valeurs déjà vues, ajoute les nouvelles sorties avec leurs témoins
d’atteignabilité, puis déplace la tête dans `processed`.

La terminaison est constructive. Chaque étape non terminale augmente la
longueur de `processed`, dont les valeurs distinctes s’injectent dans
`Fin capacity`. Le carburant `capacity + 1` ne peut donc pas s’épuiser avec une
file non vide.

La liste finale `allReachableLatents` est :

- saine : tout élément énuméré est atteignable ;
- complète : tout latent atteignable est présent ;
- stable : toutes ses prédictions sont présentes ;
- sans doublon ;
- issue d’une exécution terminée de la liste de travail.

Le module
[FiniteCertificate](../../ConstitutiveCircularity/Latent/FiniteCertificate.lean)
énumère ensuite sans doublon :

```text
transitionPairs(
  closure.allReachableLatents,
  closure.actions.values)
```

Si `Z` est le nombre de latents atteignables et `I` le nombre d’entrées de
transition, le
certificat établit exactement :

```text
P = Z × I
```

Le champ Lean `closure.actions` conserve son nom historique, mais son type est
la présentation finie du paramètre générique `Input`. La théorie autonome
n’impose donc pas que toute entrée contractuelle soit interprétée comme une
action au sens d’une instance particulière.

Chaque couple possède un reçu abstrait indexé par son témoin
d’atteignabilité, l’appartenance positive de l’entrée et l’égalité de sa
sortie avec `predict`.

Ce certificat porte sur la dynamique mathématique fournie. Il ne certifie pas
à lui seul l’identité d’un exécutable externe.

## 19. Raccord générique aux productions et au grouping

Le grouping ne fonde ni le contrat futur ni la mémoire comportementale. Il
vient en aval d’exécutions et de productions effectivement réalisées.

Le raccord suit l’ordre :

```text
exécution certifiée
→ production avec reçu dépendant de sa source
→ occurrences conservées
→ grouping exécuté
→ désaccord construit depuis les productions conservées
→ expérience finie différente
→ FutureSeparator
→ distinction dans toute ExactRealization
```

Le module
[Grouping.Production](../../ConstitutiveCircularity/Grouping/Production.lean)
conserve l’origine de chaque cible dans le type de son reçu.

Le module
[Continuation.ProducedGroupingSeparation](../../ConstitutiveCircularity/Continuation/ProducedGroupingSeparation.lean)
élimine un désaccord déjà construit vers :

- les exécutions contractuelles correspondantes ;
- une expérience finie portant leur différence ;
- un `FutureSeparator` ;
- une distinction nécessaire dans toute réalisation exacte.

Le module générique ne fabrique pas le désaccord depuis des reçus opaques. Une
application concrète doit consommer les productions réellement retenues par
son grouping pour construire ce désaccord.

Le module
[Continuation.CommonMemoryGrouping](../../ConstitutiveCircularity/Continuation/CommonMemoryGrouping.lean)
traite séparément le cas où les exécutions aboutissent à une même mémoire
terminale et en déduit l’équivalence future des terminaux.

Une production conservée dans une structure mais ignorée par la preuve ne
suffit pas. La dépendance constitutive réside dans la consommation effective
du reçu produit.

## 20. Conséquence pour une géométrie latente

La mémoire comportementale est constituée avant toute géométrie latente.

L’ordre est :

```text
contrat
→ continuations et outcomes
→ séparateurs finis
→ mémoire comportementale
→ latent calculatoire
→ géométrie éventuelle du latent
```

Une géométrie peut organiser les latents par distances, voisinages, chemins ou
coordonnées. Elle reste libre à l’intérieur d’une fibre contractuelle et peut
conserver des informations supplémentaires.

Elle ne peut cependant pas devenir l’autorité qui décide rétroactivement
quelles distinctions étaient constitutives. Cette autorité appartient au
contrat et aux séparateurs produits en amont.

Le résultat Lean est précisément la nécessité sous transformation fidèle : si
deux latents atteignables appartiennent à des fibres contractuelles distinctes,
une transformation fidèle ne peut pas les identifier. La lecture de ce
résultat comme contrainte sur une géométrie latente est une conséquence
interprétative : elle suppose que les opérations géométriques revendiquées
comme fidèles sont représentées par de telles transformations.

La théorie ne choisit donc pas une métrique canonique. Elle fournit un critère
pour toute géométrie candidate : les opérations présentées comme fidèles
doivent respecter l’abstraction contractuelle et conserver les séparations
entre fibres.

Cette position distingue :

- compatibilité géométrique ;
- complétude d’une représentation globale ;
- identification de deux distinctions ;
- fidélité au contrat qui les a produites.

La seule complétude descriptive d’une géométrie ne prouve donc pas son
exactitude relativement au contrat. Cette exactitude exige séparément la
conservation des fibres que le contrat distingue.

## 21. Critère de localisation

La localisation catégorique n’est pas encore un objet formalisé dans les
modules `Latent`. La lecture suivante est donc un critère de recherche dérivé
de la théorie, et non un théorème Lean déjà déclaré.

Soient une catégorie `C`, une classe `W` de morphismes de `C` et une
comparaison `F` des sources ou mémoires contractuelles vers les objets de
`C`. Localiser en `W` signifie rendre formellement inversibles les morphismes
de `W`. La théorie localisée ne retient alors que les observations invariantes
sous `W`.

Pour un contrat futur fixé, la question constitutive est :

```text
Outcome(left, experiment) ≠ Outcome(right, experiment)
→ F(left) et F(right) restent non isomorphes dans C[W⁻¹] ?
```

Le contrat et la classe `W` sont définis indépendamment. La condition n’est
donc pas une tautologie :

- le contrat détermine les séparateurs produits ;
- `F` détermine la comparaison avec les objets géométriques ;
- `W` détermine les morphismes rendus réversibles ;
- leur comparaison détermine si la localisation reste fidèle aux observations
  que la représentation prétend réaliser.

L’oubli produit par une localisation n’est pas un défaut absolu. Il devient
pertinent lorsqu’une interprétation prétend représenter exactement un contrat
dont cette localisation rend invisibles certains séparateurs.

Une extension extérieure exacte devrait séparer trois obligations.

1. Avant localisation, l’affectation d’objets `F₀` doit réfléchir tout
   isomorphisme préexistant vers `FutureEquivalent`. Elle peut conserver des
   distinctions supplémentaires ; exiger déjà la réciproque rendrait la
   localisation redondante.
2. La sûreté de l’inversion doit être démontrée pour tous les isomorphismes
   produits dans `C[W⁻¹]`. Une voie constructive consiste à produire un
   invariant comportemental `B`, à démontrer qu’il envoie `W` sur des
   isomorphismes, puis à le faire descendre en `B̄` par la propriété de la
   localisation.
3. La complétude doit construire, pour deux sources futures-équivalentes, un
   isomorphisme localisé. La forme de référence utilise un objet canonique par
   mémoire et des zigzags finis de morphismes de `W` positivement construits.
   Recevoir directement l’isomorphisme final ne satisfait pas cette
   obligation.

La cible composée serait alors :

```text
Q(F₀(left)) ≅ Q(F₀(right))
↔ FutureEquivalent(left, right)
```

Ce biconditionnel reste une cible de recherche extérieure, non une hypothèse
du raccord latent. La localisation demeure facultative pour le noyau latent
et pour une instance JEPA. Sa valeur scientifique serait de classifier les
identifications légitimes d’une géométrie ou d’une théorie homotopique choisie
indépendamment du contrat.

## 22. Relation avec des théories existantes

### 22.1 Myhill–Nerode

L’équivalence par toutes les continuations et la mémoire minimale rappellent
Myhill–Nerode. Le contrat présent observe cependant lectures, événements,
transitions et admissions typées, et non la seule acceptation d’un mot.

### 22.2 Représentations d’état prédictif

Une signature comportementale décrit un état par les résultats d’expériences
futures. La particularité constructive est qu’une base finie doit porter sa
preuve de complétude et que sa signature est effectivement produite.

### 22.3 Bisimulation et homomorphismes

La commutation des transitions, événements et lectures est proche des
homomorphismes et bisimulations de systèmes. La théorie ajoute les transports
exacts des admissions, la provenance positive et la distinction entre
fidélité contractuelle et égalité du calcul latent brut.

### 22.4 Lecture coalégébrique

Un contrat déterministe peut être lu comme une machine à sorties dont les
états sont comparés par leur comportement complet. La sémantique finale
éclaire `FutureEquivalent`, tandis que la théorie locale insiste sur la
construction positive des présentations, représentants et transports.

### 22.5 Portée propre de l’articulation

Ni le quotient comportemental, ni la représentation prédictive, ni la
bisimulation ne sont isolément nouveaux.

La contribution propre recherchée réside dans leur articulation constructive :

- contrat indépendant ;
- outcomes finis produits ;
- séparateurs positifs ;
- mémoire exacte et minimale ;
- admissions en `Type` transportées exactement ;
- latent comme raffinement atteignable ;
- factorisation observationnelle puis dynamique ;
- équivalences et projections construites depuis des représentants positifs ;
- transformations fidèles et morphismes dynamiques ;
- histoires dynamiques, persistance de la détermination et frontières sur les
  cibles produites ;
- fermeture finie exécutée ;
- provenance opérationnelle consommée jusqu’à la séparation ;
- nécessité des distinctions à travers toute transformation fidèle.

L’objet scientifique est cette chaîne entière, pas la seule ressemblance de
sa conclusion avec un résultat classique.

## 23. Architecture formelle réalisée

Le noyau commun comprend maintenant quarante-trois modules `Latent`, auxquels le
raccord ajoute deux modules génériques `Continuation` placés en amont. Leur
ordre principal est :

```text
BehavioralPresentation
Coverage
AdmissionPresentation
CoveredExactMemory
EffectiveRealizationQuotient
Reachability
BehavioralMinimality
FoundationAdapter
MemoryImage
Refinement
ReachableRepresentation
ModelInputSufficiency
CoveredContractMemory
EffectiveBehavioralQuotient
Rollout
DirectHorizon
ContractMemoryEquivalenceOnImage
ContractMemoryProjectionOnImage
ContractMemoryEquivalence
ContractMemoryProjection
FoundationCompatibility
EquivalentContractAbstraction
ProjectedContractAbstraction
CoveredContractMemoryProjectionAdapter
ContractAbstraction
Transformation
TransformationAlgebra
DynamicTransformation
TransformationNecessity
AlignmentTransformation
ConstitutivePersistence
ConstitutivePersistenceAlignment
ContractAlignment
ObservationalFactorization
DynamicFactorization
FoundationCompatibilityOnImage
FiniteBehaviorKey
FiniteCarrier
FiniteCarrierAdapter
FiniteModelInputs
FiniteClosure
FiniteCertificate
FiniteAlignmentCertificate
```

Cette liste est une linéarisation du graphe partiel, pas une affirmation que
chaque module dépend du précédent.

Les propriétaires principaux sont :

| Ressource | Module propriétaire |
| --- | --- |
| couverture positive | `Latent.Coverage` |
| portée atteignable | `Latent.Reachability` |
| réalisation minimale | `Latent.BehavioralMinimality` |
| relation de fibre générique | `Continuation.EffectiveProjectionQuotient` |
| adaptation historique exacte | `Continuation.Reconstruction.HistoricalExactnessAdapter` |
| présentation effective d’une mémoire couverte | `Latent.EffectiveRealizationQuotient` |
| présentation effective comportementale | `Latent.EffectiveBehavioralQuotient` |
| suffisance reconstructive | `Latent.FoundationAdapter` |
| accord global avec les factorisations | `Latent.FoundationCompatibility` |
| accord strictement sur image | `Latent.FoundationCompatibilityOnImage` |
| image couverte d’une mémoire | `Latent.MemoryImage` |
| semi-conjugaison | `Latent.Refinement` |
| exactitude des rollouts | `Latent.Rollout` |
| suffisance de l’entrée | `Latent.ModelInputSufficiency` |
| équivalence de mémoires | `Latent.ContractMemoryEquivalence` |
| projection vers la mémoire minimale | `Latent.ContractMemoryProjection` |
| abstraction commune | `Latent.ContractAbstraction` |
| transformation fidèle | `Latent.Transformation` |
| algèbre des transformations | `Latent.TransformationAlgebra` |
| morphisme dynamique strict | `Latent.DynamicTransformation` |
| nécessité des distinctions | `Latent.TransformationNecessity` |
| persistance le long des histoires produites | `Latent.ConstitutivePersistence` |
| raccord des persistances aux séparateurs | `Latent.ConstitutivePersistenceAlignment` |
| factorisation observationnelle | `Latent.ObservationalFactorization` |
| factorisation dynamique | `Latent.DynamicFactorization` |
| fermeture finie | `Latent.FiniteClosure` |
| produit exact `Z × I` | `Latent.FiniteCertificate` |

Les modules sont intégrés à la stratification, aux frontières d’import et à
l’agrégateur public du dépôt. Leur ordre d’import direct suit le graphe
constitutif.

## 24. Ce que la théorie affirme

Les résultats qui emploient une mémoire exacte et comportementalement minimale
sont conditionnels à la construction compatible d’une
`BehavioralPresentation` et d’une `AdmissionPresentation`.

Le noyau formalisé établit notamment :

1. la nécessité de chaque distinction future dans toute réalisation exacte ;
2. la distinction entre exactitude et minimalité ;
3. la nécessité d’une présentation exacte des admissions ;
4. la semi-conjugaison du latent atteignable vers la mémoire ;
5. l’exactitude de tout rollout fini ;
6. l’obstruction créée par une entrée déterministe qui fusionne deux classes ;
7. la factorisation observationnelle par toute réalisation exacte ;
8. la factorisation dynamique lorsqu’une dynamique de signatures est fournie ;
9. l’équivalence construite de deux mémoires minimales couvertes ;
10. la projection construite de toute mémoire exacte plus fine couverte ;
11. la canonicité fonctionnelle de ces applications ;
12. la conservation des fibres par toute transformation fidèle ;
13. l’identité et la composition des transformations fidèles ;
14. le transport strict des entrées, graines, prédictions et rollouts par les
    morphismes dynamiques ;
15. la persistance de la mémoire contractuelle le long de toute histoire
    finie de morphismes dynamiques produits ;
16. l’exactitude de la cible persistée et sa séparation par les frontières
    futures ou d’admission ;
17. le calcul constructif de la fermeture atteignable finie ;
18. l’énumération exacte et sans doublon des `Z × I` transitions ;
19. la présentation effective des fibres de toute réalisation globalement
    couverte depuis une unique section positivement construite ;
20. l’accord bidirectionnel entre fibre comportementale positive et
    équivalence de tous les futurs ;
21. la descente canonique et l’unicité ponctuelle des applications invariantes ;
22. l’accord de cette descente avec les équivalences et projections latentes
    existantes, globalement ou sur leur image exacte.

## 25. Ce que la théorie n’affirme pas

La théorie autonome ne prétend pas :

- que tout système possède une base future finie ;
- que tout latent est fini ;
- qu’une réalisation exacte est automatiquement minimale ;
- que l’équivalence future suffit à transporter les types `Allow` ;
- qu’une égalité observationnelle fournit automatiquement une dynamique de
  signatures ;
- que toute mémoire est globalement couverte par une source ;
- que deux porteurs latents doivent être isomorphes ;
- qu’une géométrie ou une métrique canonique est imposée ;
- qu’une localisation particulière efface effectivement un séparateur ;
- qu’un exécutable externe réalise une dynamique mathématique sans certificat
  supplémentaire ;
- qu’une application concrète hérite des théorèmes sans construire toutes les
  ressources exigées.

Ces limites ne sont pas des lacunes dissimulées. Elles fixent les interfaces
exactes entre la théorie commune et ses réalisations possibles.

## 26. Critère de fermeture théorique

Une réalisation de la théorie satisfait le noyau commun lorsque :

- une présentation des classes de futurs est positivement fournie ;
- une présentation exacte compatible des types d’admission est positivement
  fournie ;
- `q` est une `ExactRealization` ;
- les fibres de `q` sont exactement les classes de futurs ;
- les admissions sont transportées par `ExactTypeTransport` ;
- les sources couvertes sont fermées par toute transition du contrat ;
- l’entrée déterministe ne dépend pas du témoin de couverture et reste
  suffisante ;
- l’abstraction de chaque graine égale la projection contractuelle ;
- la prédiction commute avec la transition réduite sur toute la portée
  atteignable ;
- tout rollout fini est exact ;
- les équivalences ou projections de mémoire sont construites depuis des
  représentants positifs ;
- toute présentation effective globale consomme une section positivement
  construite, tandis qu’un résultat sur image conserve son témoin ;
- toute identification admissible consomme une `RepresentationSufficient` et
  conserve les transports exacts des types `Allow` ;
- toute factorisation d’une application invariante consomme la présentation
  commune et son unicité ponctuelle, sans reconstruire ses représentants ;
- toute transformation fidèle conserve l’abstraction contractuelle commune ;
- tout morphisme dynamique revendiqué transporte les entrées et commute avec
  les calculs produits ;
- toute persistance revendiquée conserve l’histoire produite, transporte le
  témoin d’atteignabilité et calcule exactement sa réalisation cible ;
- toute frontière sur deux cibles persistées reçoit deux
  `PersistentLatentRunTarget` et consomme leurs `targetExact` ainsi que leurs
  `passageExact` avant d’appliquer le séparateur correspondant ;
- toute factorisation dynamique possède sa `SignatureDynamics` ;
- toute fermeture finie revendiquée est saine, complète, stable, sans doublon
  et constructivement terminée ;
- aucune sélection cachée, aucun quotient opaque et aucun axiome interdit
  n’intervient.

Le noyau générique fournit les types, les constructeurs et les théorèmes qui
expriment ces obligations. Une application ne devient une réalisation qu’en
fournissant positivement leurs données.

## 27. Conclusion

La théorie constitutive du latent est autonome à l’égard de toute famille de
modèles particulière.

Elle part d’un contrat qui produit des continuations, des outcomes et des
séparateurs. Lorsqu’une présentation des classes de futurs et une présentation
exacte compatible des admissions sont positivement fournies, elles constituent
une mémoire comportementale dont les fibres sont exactement les classes de
futurs. Le latent vient comme un raffinement calculatoire au-dessus de cette
mémoire ; sa dynamique est exacte après abstraction sur toute sa portée
atteignable.

Les changements de coordonnées, les détails internes et les géométries
latentes restent libres à l’intérieur des fibres. La séparation entre fibres
est nécessaire. Les transformations fidèles peuvent oublier le surplus ;
elles ne peuvent pas effacer ce que le contrat a distingué.

L’ordre constitutif final est :

```text
contrat
→ comportement fini observable
→ séparateurs
→ présentation comportementale
→ présentation exacte compatible des admissions
→ mémoire exacte et minimale
→ présentation effective et autorité reconstructive
→ latent atteignable
→ abstraction et rollout
→ transformations fidèles
→ morphismes dynamiques et histoires produites
→ persistance constitutive de la détermination
→ géométrie ou localisation éventuelle
```

Une application calculée, apprise ou déployée peut ensuite réaliser cette
structure. Elle en demeure l’instance, jamais la fondation.
