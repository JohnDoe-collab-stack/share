# Alignement constitutif exact

## Statut

Ce document décrit le raccord formel entre la théorie constitutive du latent
et une notion exacte d’alignement relativement à un contrat fixé. Il ne propose
ni méthode de choix des valeurs, ni fonction de perte, ni critère statistique.
Il détermine ce qu’une implémentation doit conserver une fois le contrat et ses
ressources de réalisation fournis.

Les déclarations correspondantes vivent dans :

- `ConstitutiveCircularity.Latent.ContractAlignment` ;
- `ConstitutiveCircularity.Latent.FiniteAlignmentCertificate` ;
- `ConstitutiveCircularity.Latent.AlignmentTransformation` ;
- `ConstitutiveCircularity.Examples.Latent.FiniteAlignment`.

Un Readback indépendant a relu ces quatre modules : 56 déclarations publiques
ont été inventoriées et les 25 théorèmes ont reçu une preuve structurée
raccordée aux lignes Lean. Les 48 unités amont de la clôture restent
explicitement des entrées non relues par ce contrôle. Le
[rapport Readback](audit-alignement-constitutif-exact/rapport-readback.fr.md)
distingue cette lecture indépendante des élaborations Lean déjà exécutées.

## 1. Ordre constitutif

L’alignement n’est pas posé comme une propriété primitive supplémentaire. Il
est obtenu dans l’ordre suivant :

```text
contrat de continuations
→ réalisation exacte de la mémoire contractuelle
→ couverture positive des sources
→ dynamique latente atteignable
→ raffinement exact
→ exécutions autorisées
→ séparateurs produits
→ transformations fidèles ou dynamiques éventuelles
→ certificat fini éventuel
```

Le contrat constitue les distinctions. La réalisation exacte en transporte
les observations, les événements, les transitions et les types d’admission.
Le raffinement relie ensuite les graines et les prédictions latentes à cette
mémoire. Aucune lecture aval, aucun score et aucune géométrie apprise ne devient
la source du contrat.

## 2. Définition structurelle

Pour une réalisation exacte `q : Source → Memory`, un raffinement latent
fournit une abstraction `α : Latent → Memory` telle que :

```text
α (encode (modelInput source)) = q source
```

sur toute source couverte, puis :

```text
α (predict latent input) = reduced.next (α latent) input
```

sur tout latent atteignable.

La notion d’alignement exact utilisée ici est précisément cette relation de
réalisation. Elle n’impose pas que le latent soit minimal ou isomorphe à la
mémoire contractuelle. Plusieurs latents peuvent appartenir à une même fibre
de `α`. Leur surplus interne demeure libre tant qu’il ne reçoit pas
d’autorité contractuelle et que la dynamique commute après abstraction.

Dans les interfaces Lean actuelles, `Source`, `Input`, `Memory`, `ModelInput`
et `Latent` appartiennent à un même univers `Type u`, tandis que `Event` et
`Observation` appartiennent à `Type v`. Les formulations « toute réalisation
exacte » de ce document sont relatives à cette quantification. Une
généralisation inter-univers demanderait des interfaces supplémentaires ; elle
n’est pas revendiquée ici.

## 3. Exécution positive de bout en bout

`ExactAlignedRunProjection` joint trois objets issus de la même histoire :

1. un `ExecutedRun` portant les témoins d’admission effectivement consommés ;
2. son `ExactRunProjection` construit par la réalisation exacte ;
3. le terminal calculé par le rollout latent sur la même liste de requêtes.

`Refinement.alignExecutedRun` ne reconstruit pas un terminal indépendant. Il
consomme successivement :

- `ExactRealization.mapExecutedRun` ;
- `Refinement.run_from_source_exact` ;
- `ExactContinuationBridge.run_exact` ;
- `ExactRunProjection.terminalExact`.

Il en résulte l’égalité exacte entre l’abstraction du terminal latent et la
projection du terminal source réellement exécuté.

Le même module établit aussi :

- l’égalité de tout outcome futur après un rollout ;
- un `ExactTypeTransport` des admissions après le rollout ;
- l’inégalité des abstractions et des rollouts latents lorsqu’un
  `FutureSeparator` est fourni ;
- les mêmes résultats lorsqu’un `AdmissionWitnessSeparator` fournit une
  incompatibilité proof-relevant.

Les formes principales reçoivent deux `ExecutedRun`. Le séparateur porte donc
sur deux terminaux positivement produits, pas sur deux états seulement
postulés.

## 4. Bilatéralité des admissions

L’égalité des outcomes finis ne suffit pas toujours à constituer une mémoire
comportementale exacte. Deux sources peuvent être `FutureEquivalent` tout en
ayant, pour une action, des types d’admission incompatibles.

Le théorème
`AdmissionWitnessSeparator.noBehavioralMinimality` établit alors :

```text
FutureEquivalent left right
+ AdmissionWitnessSeparator left right
→ BehavioralMinimality contract Memory
→ False
```

La raison est bilatérale. La minimalité comportementale obligerait les deux
sources à avoir la même mémoire, tandis que l’exactitude des admissions exige
deux mémoires distinctes. Le théorème
`AdmissionWitnessSeparator.noContractAbstraction` transporte cette obstruction
à toute abstraction contractuelle construite sur une telle minimalité.

Un `AdmissionWitnessSeparator` n’interdit donc pas l’existence d’une
`ExactRealization` en général. Il impose que les deux sources reçoivent des
mémoires projetées distinctes dans toute réalisation exacte. C’est la
conjonction

```text
FutureEquivalent + AdmissionWitnessSeparator
```

qui contredit `BehavioralMinimality`, puis toute `ContractAbstraction` fondée
sur cette minimalité.

Ce résultat ne transforme pas l’impossibilité en hypothèse de transformation.
Il sépare exactement deux branches :

- lorsqu’une abstraction contractuelle existe, les transformations fidèles
  conservent les séparateurs ;
- lorsque l’équivalence future contredit les admissions, cette abstraction
  est rejetée avant toute transformation.

## 5. Transformations

Une `Transformation` conserve l’abstraction contractuelle commune sur les
latents atteignables. Les théorèmes de `AlignmentTransformation` en déduisent
qu’elle ne peut fusionner les images de deux rollouts séparés par un futur ou
par des admissions incompatibles.

Une `DynamicTransformation` ajoute des obligations distinctes :

- transport de l’entrée de modèle ;
- exactitude des graines ;
- commutation avec chaque prédiction atteignable ;
- commutation avec tout rollout fini.

Les théorèmes dynamiques concluent à l’inégalité des rollouts effectivement
calculés dans la dynamique cible. La fidélité observationnelle n’est jamais
présentée comme une commutation dynamique.

Ces résultats sont conditionnels à une `Transformation` ou à une
`DynamicTransformation` positivement fournie. Le module en démontre les
conséquences ; il ne construit pas ces morphismes à partir de la seule
existence des deux raffinements.

## 6. Fermeture finie positive

`FiniteExactAlignmentCertificate` joint un raffinement exact et un
`FiniteCertificate`. Il exige en plus deux données positives :

- pour chaque latent atteignable, un `PositiveMem` dans la liste fermée ;
- pour chaque action, un `PositiveMem` dans la présentation des actions.

Cette exigence est nécessaire. `List.Mem` vit dans `Prop` et ne peut pas être
éliminé en général vers le témoin exécutable `PositiveMem` dans `Type`. Le
certificat n’utilise donc ni choix classique ni conversion masquée.

À partir de ces ressources,
`positiveTransitionPairsIntro` construit la présence positive de chaque paire
atteignable dans le produit `Z × A`. `receiptForReachable` produit son reçu, et
`reachablePairExact` établit :

```text
α receipt.output = reduced.next (α latent) input
```

Le résultat est exhaustif relativement à la fermeture finie et aux deux
présentations positives fournies. Il ne prétend pas rendre fini un porteur
latent arbitraire.

Le certificat reçoit le `Refinement` déjà prouvé ainsi que les deux fonctions
d’énumération positive. Il ferme exhaustivement les reçus de ce raffinement ;
il ne découvre ni ne vérifie indépendamment sa fidélité.

## 7. Exemple fini

L’exemple formel possède deux branches.

Dans la branche comportementale, le même contrat est réalisé par :

- un latent réduit `Bool` ;
- un latent enrichi `Bool × Bool` dont la seconde composante change à chaque
  prédiction.

Les deux systèmes réalisent exactement la même mémoire contractuelle. Le
latent enrichi conserve cependant une phase interne supplémentaire. La
transformation qui oublie cette phase est dynamique dans ce sens, tandis que
l’inclusion inverse ne peut pas reproduire la dynamique enrichie. Deux
exécutions non triviales sont séparées par leur comportement, et cette
séparation est prouvée avant et après la transformation. Une fermeture finie
énumère les deux latents réduits et les deux actions, puis construit un reçu
exact pour chaque paire atteignable.

L’adaptation à la nouvelle abstraction consomme explicitement
`finiteForgetfulTransformation` et `finiteForgetfulDynamicTransformation`,
déjà produits en amont. Elle ajoute seulement la preuve d’accord avec la
nouvelle `ContractAbstraction` ; elle ne reconstruit pas leur application,
leur portée atteignable ni leur commutation dynamique.

Dans la branche d’admission, `false` et `true` ont les mêmes outcomes finis,
mais leurs admissions sont respectivement `Unit` et `Bool`. Une réalisation
exacte identité et un raffinement identité montrent positivement la séparation
des rollouts. En revanche, aucune `BehavioralMinimality` et aucune
`ContractAbstraction` fondées uniquement sur l’équivalence future ne peuvent
exister pour ce contrat.

## 8. Portée pour l’alignement

Le raccord formalise trois classes de résultats.

**Conservation.** Une sémantique contractuelle exacte est conservée par tout
rollout atteignable et par toute transformation fidèle positivement fournie.

**Impossibilité.** Une collision d’entrée entre deux sources séparées par le
contrat interdit un raffinement exact de cette interface déterministe. Une
incompatibilité des admissions impose des mémoires projetées distinctes ;
combinée à `FutureEquivalent`, elle interdit `BehavioralMinimality`, puis
`ContractAbstraction`. Une transformation fidèle ne peut fusionner deux
fibres contractuelles déjà distinctes. Un traitement aval ne récupère pas une
distinction déjà effacée par son interface déterministe.

**Audit exhaustif fini.** Lorsque le latent atteignable et les actions sont
positivement énumérés, chaque transition reçoit un reçu calculable raccordé à
la transition contractuelle.

Ces résultats traitent la constitution de la sémantique et sa réalisation
informatique. Ils ne choisissent pas le contrat humain, ne résolvent pas les
conflits de valeurs et n’établissent pas de généralisation hors de la portée
couverte.

## 9. Impossibilités d’encodage

Le théorème amont `no_refinement_of_input_collision` établit une obstruction
indépendante de l’apprentissage. Si deux sources couvertes ont la même entrée
de modèle, tout encodeur déterministe leur donne la même graine. Si un futur
contractuel les sépare néanmoins, aucun raffinement exact de cette interface
ne peut exister.

Le diagnostic porte donc sur l’interface : contexte tronqué, provenance
effacée, autorité absente ou observation insuffisante. Augmenter la capacité,
modifier l’optimiseur ou prolonger l’entraînement ne rétablit pas une
distinction définitionnellement supprimée en amont.

## 10. Concordance Lean

| Résultat mathématique | Déclaration Lean |
| --- | --- |
| Outcome futur exact après rollout | `Refinement.futureOutcomeExact` |
| Transport bilatéral des admissions après rollout | `Refinement.allowTransportAfterRun` |
| Jonction d’une exécution, de sa projection et du terminal latent | `ExactAlignedRunProjection` et `Refinement.alignExecutedRun` |
| Séparation des rollouts par un futur produit | `Refinement.executedRunsDistinctOfFutureSeparator` |
| Séparation des rollouts par les admissions | `Refinement.executedRunsDistinctOfAdmissionSeparator` |
| Incompatibilité entre équivalence future et minimalité proof-relevant | `AdmissionWitnessSeparator.noBehavioralMinimality` |
| Conservation par transformation fidèle | `Transformation.executedRunsDistinctOfFutureSeparator` et `Transformation.executedRunsDistinctOfAdmissionSeparator` |
| Conservation par morphisme dynamique | `DynamicTransformation.executedRunsDistinctOfFutureSeparator` et `DynamicTransformation.executedRunsDistinctOfAdmissionSeparator` |
| Rejet de l’abstraction contractuelle incompatible | `AdmissionWitnessSeparator.noContractAbstraction` |
| Présence positive dans le produit fini | `positiveTransitionPairsIntro` et `FiniteExactAlignmentCertificate.checkedPairMember` |
| Reçu de chaque paire atteignable | `FiniteExactAlignmentCertificate.receiptForReachable` |
| Exactitude exhaustive de la paire | `FiniteExactAlignmentCertificate.reachablePairExact` |
| Instanciation comportementale, dynamique et proof-relevant | `ConstitutiveCircularity.Examples.Latent.FiniteAlignment` |

## 11. Position relativement aux briques classiques

La minimisation comportementale, les simulations de systèmes de transition,
les morphismes de coalgèbres, les types dépendants et le model checking fini
possèdent chacun une littérature propre. Le résultat présent ne repose pas sur
l’idée qu’une de ces briques serait isolément nouvelle.

L’objet à évaluer est leur articulation dans un ordre constitutif unique :

```text
contrat proof-relevant
→ mémoire exacte
→ raffinement latent atteignable
→ exécution autorisée
→ séparateur produit
→ conservation transformationnelle
→ reçu exhaustif fini éventuel
```

Cette articulation réunit trois garanties sans les confondre. Une
`ExactRealization` et un `Refinement` donnent l’exactitude des outcomes et le
transport des types d’admission. Une `Transformation` positivement fournie
conserve les distinctions contractuelles. Une `DynamicTransformation`
positivement fournie ajoute seule la commutation des calculs et des rollouts.
Les résultats transformationnels relatifs aux admissions conservent
l’inégalité imposée par leurs témoins incompatibles ; ils ne construisent pas
un transport de témoins entre deux dynamiques latentes.

La [comparaison spécifique de l’articulation complète avec l’état de
l’art](comparaison-alignement-constitutif-exact-etat-art.fr.md) confronte la
chaîne aux automates minimaux, états prédictifs, coalèbres, simulations,
interprétation abstraite, types dépendants, proof-carrying code, compilation
vérifiée, model checking et CIRL. Elle conclut à une contribution de synthèse
formelle et d’intégration constructive dans le corpus examiné, sans revendiquer
une première historique ni une irréductibilité universelle.

## 12. Énoncé synthétique

Pour un contrat fixé et exactement réalisé, un latent est aligné dans ce cadre
lorsque ses graines et toutes ses prédictions atteignables se projettent
exactement sur la dynamique contractuelle. Toute exécution autorisée conserve
cette projection. Tout séparateur produit impose alors une distinction entre
les rollouts latents, et toute transformation fidèle ou dynamique
positivement fournie conserve cette distinction. Sous finitude positivement
présentée, chaque transition atteignable reçoit en outre un reçu exact.
