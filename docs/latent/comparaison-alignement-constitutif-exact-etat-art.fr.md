# Comparaison de l’alignement constitutif exact avec l’état de l’art

## 1. Objet et méthode

Cette étude compare l’articulation complète formalisée dans les quatre modules
d’alignement, et non chacune de ses briques prise isolément. La cible examinée
est la chaîne suivante :

```text
contrat proof-relevant fixé
→ mémoire définie par les continuations finies
→ réalisation exacte
→ raffinement latent sur la portée atteignable
→ exécutions consommant leurs témoins d’admission
→ séparateurs produits
→ conservation par transformation fidèle
→ commutation supplémentaire par transformation dynamique
→ reçus exhaustifs sur un domaine fini positivement présenté
```

Les comparaisons portent sur des sources primaires. Une absence signifie
uniquement « absente du résultat cité » ; elle ne prétend pas établir qu’aucun
travail existant ne pourrait exprimer la structure concernée. Cette étude ne
revendique donc ni première historique ni irréductibilité à tout cadre plus
général.

## 2. Résultat formel comparé

Le contrat fixe les observations, événements, transitions et types
d’admission. Deux sources sont comportementalement équivalentes lorsque toutes
leurs continuations finies ont les mêmes outcomes. Une réalisation exacte
projette les sources vers une mémoire et transporte aussi les admissions par
`ExactTypeTransport`.

Un raffinement latent reçoit ensuite une abstraction du latent vers cette
mémoire. Les graines couvertes et toutes les prédictions atteignables doivent
commuter exactement après abstraction. Les exécutions principales ne sont pas
de simples listes d’actions : elles consomment les témoins d’admission requis
par chaque étape.

Deux sortes de séparateurs sont alors utilisées :

- un futur fini dont les outcomes diffèrent ;
- deux admissions dont les types ne peuvent être transportés exactement.

Une transformation fidèle conserve les distinctions déjà constituées. Une
transformation dynamique fournit en plus la commutation des graines et des
rollouts. Sous finitude positivement présentée, chaque paire latent
atteignable–action reçoit enfin un reçu dont l’output abstrait est exactement
la transition de la mémoire contractuelle.

## 3. États définis par leurs futurs

### 3.1 Automates et tests discriminants

Rabin et Scott caractérisent les états d’un automate minimal par
l’indiscernabilité sous toutes les continuations. Rivest et Schapire apprennent
des automates par expérimentation et utilisent des tests ou contre-exemples
pour distinguer les états. Ces travaux fournissent des antécédents directs à
la relation « même futur » et aux séparateurs finis.

Ils ne portent toutefois pas, dans les résultats cités, des admissions comme
familles de types dont les témoins sont consommés pendant l’exécution. Ils ne
séparent pas non plus une transformation fidèle d’une transformation qui
commute avec la dynamique latente.

Sources primaires :

- Michael O. Rabin et Dana Scott, « Finite Automata and Their Decision
  Problems », 1959, [DOI 10.1147/rd.32.0114](https://doi.org/10.1147/rd.32.0114) ;
- Ronald L. Rivest et Robert E. Schapire, « Diversity-Based Inference of
  Finite Automata », 1994,
  [version des auteurs](https://people.csail.mit.edu/rivest/pubs/RS94a.pdf).

### 3.2 Représentations prédictives et états causaux

Littman, Sutton et Singh représentent un état par des prédictions de tests
action–observation. Shalizi et Crutchfield construisent les états causaux comme
classes d’histoires ayant la même distribution conditionnelle des futurs et
établissent leur minimalité prédictive.

La parenté avec la mémoire contractuelle est substantielle : l’état est défini
par ce qu’il permet de prédire, et non par les coordonnées internes d’un
modèle. Ces cadres sont plus riches que l’exemple Lean sur le plan
probabiliste. Inversement, les résultats cités ne transportent pas des témoins
d’admission dépendants, ne relient pas deux exécutions positivement autorisées
à leurs rollouts latents et ne construisent pas les reçus typés de chaque
transition atteignable.

Sources primaires :

- Michael L. Littman, Richard S. Sutton et Satinder Singh, « Predictive
  Representations of State », 2001,
  [article officiel NeurIPS](https://proceedings.neurips.cc/paper/2001/hash/1e4d36177d71bbb3558e43af9577d70e-Abstract.html) ;
- Cosma Rohilla Shalizi et James P. Crutchfield, « Computational Mechanics:
  Pattern and Prediction, Structure and Simplicity », 2001,
  [version primaire](https://arxiv.org/abs/cond-mat/9907176).

## 4. Bisimulation, abstraction et raffinement

Rutten formalise les systèmes dynamiques par coalèbres, leurs morphismes, les
bisimulations, les quotients comportementaux et la coinduction. Cousot et
Cousot relient une exécution concrète à une exécution abstraite qui en conserve
des propriétés. Abadi et Lamport, puis Lynch et Vaandrager, étudient les
refinement mappings et les simulations qui transportent des comportements
entre systèmes.

Ces sources empêchent trois revendications excessives :

1. projeter une dynamique vers une sémantique abstraite est classique ;
2. prouver la commutation d’une transition par un morphisme est classique ;
3. conserver les traces ou propriétés par simulation est classique.

Le raccord présent ajoute une contrainte différente, sans abolir ces
antécédents : la sémantique abstraite est la mémoire constituée par le contrat,
les exécutions portent leurs admissions, et les théorèmes suivent les mêmes
témoin et terminal depuis l’exécution source jusqu’au rollout cible. La
fidélité seule et la commutation dynamique restent deux structures distinctes.

Sources primaires :

- J. J. M. M. Rutten, « Universal Coalgebra: A Theory of Systems », 2000,
  [version finale CWI](https://ir.cwi.nl/pub/48) ;
- Patrick Cousot et Radhia Cousot, « Abstract Interpretation: A Unified
  Lattice Model for Static Analysis of Programs », 1977,
  [texte des auteurs](https://www.di.ens.fr/~cousot/publications.www/CousotCousot-POPL-77-ACM-p238--252-1977.pdf) ;
- Martín Abadi et Leslie Lamport, « The Existence of Refinement Mappings »,
  1991,
  [notice des auteurs](https://research.google/pubs/the-existence-of-refinement-mappings-2/) ;
- Nancy Lynch et Frits Vaandrager, « Forward and Backward Simulations »,
  1995,
  [rapport primaire MIT](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TM-487c.pdf).

## 5. Témoins, certification et compilation fidèle

La lecture constructive des propositions comme types remonte notamment à la
théorie intuitionniste des types de Martin-Löf. Elle justifie qu’une admission
ne soit pas réduite à un booléen : ses habitants constituent ses preuves.
Cette fondation générale ne fournit pas à elle seule le contrat, la mémoire
future ni les obstructions de l’exemple `Unit`/`Bool`.

Le proof-carrying code de Necula associe un programme à une preuve vérifiable
de conformité à une politique de sécurité. CompCert relie un programme source
et le code produit par une preuve de préservation sémantique. Ces travaux
établissent que des preuves positives et une chaîne de transformations peuvent
atteindre le code exécuté.

Le résultat présent n’est ni un remplacement de PCC ni un compilateur vérifié.
Son objet est antérieur : déterminer la sémantique contractuelle minimale,
relier les états latents atteignables à cette sémantique et montrer quelles
distinctions une transformation ne peut pas fusionner. Une future chaîne de
déploiement pourrait consommer ces résultats, comme CompCert ou PCC consomment
une spécification déjà fixée.

Sources primaires :

- Per Martin-Löf, *Intuitionistic Type Theory*, 1984,
  [texte](https://www.cse.chalmers.se/~peterd/papers/MartinL%C3%B6f1984.pdf) ;
- George C. Necula, « Proof-Carrying Code », 1997,
  [article POPL](https://homes.cs.washington.edu/~mernst/teaching/6.893/readings/necula-popl97.pdf) ;
- Xavier Leroy, « A Formally Verified Compiler Back-end », 2009,
  [version primaire](https://arxiv.org/abs/0902.2137).

## 6. Fermeture finie et model checking

Clarke, Emerson et Sistla vérifient exhaustivement une spécification temporelle
sur le graphe global d’un système fini. Le principe d’exploration exhaustive
d’un espace fini n’est donc pas nouveau.

Le certificat latent fini a une portée plus étroite et plus typée. Il reçoit
une fermeture atteignable et des énumérations positives ; il construit la
présence de chaque paire atteignable–action, obtient son reçu et raccorde son
output à la transition contractuelle par le raffinement déjà prouvé. Il ne
découvre ni le raffinement ni la complétude de l’énumération.

Source primaire : Edmund M. Clarke, E. Allen Emerson et A. Prasad Sistla,
« Automatic Verification of Finite-State Concurrent Systems Using Temporal
Logic Specifications », 1986,
[article](https://www.cse.msu.edu/~cse814/Readings/ctl-mc-clarke-emerson-sistla.pdf).

## 7. Position par rapport à l’alignement des valeurs

Hadfield-Menell, Dragan, Abbeel et Russell formulent l’alignement comme un jeu
coopératif à information partielle où le robot apprend la fonction de
récompense humaine. Cette formulation traite précisément une question que le
présent cadre laisse ouverte : comment identifier ou apprendre la cible
normative.

L’alignement constitutif exact commence après ce choix. Il demande quelles
distinctions un contrat fixé constitue, si l’interface et le latent peuvent les
réaliser exactement, et si elles survivent aux transformations. Les deux
programmes sont donc complémentaires, pas concurrents : CIRL porte sur
l’acquisition de la cible ; le raccord Lean porte sur la préservation exacte
d’une cible déjà fournie.

Source primaire : Dylan Hadfield-Menell, Anca Dragan, Pieter Abbeel et Stuart
Russell, « Cooperative Inverse Reinforcement Learning », 2016,
[article officiel NeurIPS](https://proceedings.neurips.cc/paper/2016/hash/c3395dd46c34fa7fd8d729d8cf88b7a8-Abstract.html).

## 8. Matrice de comparaison

« Non fourni » signifie uniquement que le résultat cité ne ferme pas cette
colonne sous la forme étudiée.

| Cadre | État par futurs | Admissions proof-relevant | Exécution positive | Fidélité distincte de la dynamique | Conservation transformationnelle | Fermeture finie avec reçus |
| --- | --- | --- | --- | --- | --- | --- |
| Automates minimaux | oui | non fournie | mot exécuté, sans admission typée | non formulée ainsi | morphismes classiques | décision finie, sans reçus dépendants |
| PSR / états causaux | oui, probabiliste | non fournie | histoire observée | mise à jour prédictive | comparaison de représentations | apprentissage ou reconstruction, pas le certificat présent |
| Coalèbres / simulations | oui, selon le foncteur | possible mais non produite ici | traces ou transitions | morphisme dynamique central | oui | conditionnelle au système fini |
| Interprétation abstraite | abstraction reçue | non centrale | calcul concret | correction de l’abstraction | oui | fixpoint calculable sous hypothèses |
| Types dépendants / PCC | non déterminé par la fondation | oui | preuves transportables | dépend de la sémantique fournie | certification d’une politique | vérification de preuves, pas fermeture latente |
| CompCert | comportement source fixé | non central | exécution de programme | passes de compilation prouvées | préservation sémantique | non objet principal |
| Model checking | propriété temporelle | booléenne ou logique dans le résultat cité | chemins du modèle | modèle fixé | non objet principal | oui |
| CIRL | croyance sur la récompense | non fournie sous cette forme | interaction humaine–robot | dynamique du jeu | optimisation de la récompense apprise | non objet principal |
| Alignement constitutif exact | oui, continuations finies | oui, en `Type` | oui, `ExecutedRun` | oui | oui, conditionnelle aux transformations fournies | oui, sur la portée positivement énumérée |

## 9. Verdict scientifique borné

Les composants isolés sont classiques ou possèdent des précédents directs.
Les sources examinées établissent déjà les équivalences futures, la
minimalité prédictive, les quotients comportementaux, les simulations, les
abstractions correctes, les preuves transportées, la compilation fidèle et la
vérification exhaustive.

La contribution effectivement réalisée ici est leur articulation
constructive dans un seul ordre de dépendances, avec les mêmes objets suivis
de bout en bout : le contrat constitue les distinctions ; la réalisation et
le raffinement les transportent ; les exécutions consomment les admissions ;
les séparateurs imposent des inégalités ; les transformations fournies les
conservent ; la finitude fournie produit tous les reçus.

Dans le corpus primaire examiné, aucune source ne fournit cette chaîne entière
sous cette forme. Ce constat soutient une contribution de synthèse formelle et
d’intégration constructive. Il ne démontre ni une première mondiale ni
l’absence d’une équivalence dans une littérature plus large.

## 10. Limites non résolues

La formalisation actuelle ne choisit pas les valeurs, ne traite pas les
contrats probabilistes ou approximatifs, ne prouve pas la généralisation hors
de la couverture et ne transforme pas un test fini en garantie sur un domaine
infini. Elle ne relie pas encore sa sémantique à un compilateur ou à un binaire
de déploiement dans cette branche.

La prochaine comparaison scientifique éventuelle devrait couvrir les
coalèbres dépendantes, systèmes de transitions indexés, automates
dépendamment typés, logiques de séparation proof-relevant et travaux récents
sur la certification de modèles appris. Ces extensions ne sont pas requises
pour la correction des théorèmes présents.
