# Constitutive Circularity

[![Lean 4.33.1](https://img.shields.io/badge/Lean-4.33.1-315F83)](lean-toolchain)
[![Compilation et contrôles](https://github.com/JohnDoe-collab-stack/share/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/JohnDoe-collab-stack/share/actions/workflows/lean.yml)
**Français** · [English](README.md)

**Une architecture constitutive pour les fondements des mathématiques, formalisée en Lean 4.**

[Résultats](#résultats-principaux) · [Documentation](#documentation-scientifique) · [Vérifier les preuves](#vérification-formelle)

## Vue d’ensemble

Constitutive Circularity étudie comment se forment les objets mathématiques,
quelles distinctions une représentation doit conserver et comment certifier
ces obligations. Share en publie le noyau constructif, la couche générique,
la théorie du latent et l’instance de Gödel.

**Quand deux exécutions convergent, leur cible commune suffit-elle à
restituer ce que le contrat exige ?**

## Fondements

L’architecture triadique de Share articule trois pôles interdépendants
aux rôles irréductibles. L’exécution ne présuppose ni la prédictibilité
ni une clôture finie fixée à l’avance.

1. **Syntaxe et exécution explicite.** Les grammaires libres, les dérivations
   et les transitions conservent l’histoire de formation, sans quotients de
   type ni règles de réflexion d’égalité.
2. **Identité et admissibilité.** Hors syntaxe, les transports réversibles,
   la persistance dirigée, les congruences et les bisimulations
   preuve-pertinentes précisent ce qui se conserve. Les contrats de
   continuation et leurs familles fixent les observations et les témoins
   d’autorisation `Allow`.
3. **Certification par strate.** Les certificats relient dérivations et
   exécutions à leur sémantique dans les modèles considérés. Ils établissent
   aussi des obstructions, des séparations et des non-factorisations.

### Grouping et convergence sans quotients

Lorsque deux exécutions convergent, le [grouping](ConstitutiveCircularity/Grouping/Production.lean)
conserve chaque origine et son témoin de production. L’égalité des cibles
ne décide pas de l’identité des origines.

```mermaid
flowchart TD
    S["1 · Syntaxe et exécution"]
    S --> A["Origine A et témoin A"]
    S --> B["Origine B et témoin B"]
    A --> G(["Grouping · Cible commune"])
    B --> G
    I["2 · Identité et admissibilité"]
    G -->|Productions conservées| C["3 · Certification par strate"]
    I -->|Contrat et autorisations| C
    C -->|Projection exacte| M["Mémoire commune"]
    C -->|Séparation certifiée| D["États mémoire distincts"]
    classDef pole fill:#174664,stroke:#174664,color:#fff
    classDef grouping fill:#FFE7AD,stroke:#996015,color:#392704
    classDef dataNode fill:#EDF5F7,stroke:#548093,color:#153F51
    class S,I,C pole
    class A,B,M,D dataNode
    class G grouping
```

La cible peut servir de mémoire commune lorsque la projection vers elle
réalise exactement le contrat. Un [séparateur certifié](ConstitutiveCircularity/Continuation/ProducedGroupingSeparation.lean)
oblige toute réalisation exacte à distinguer les deux terminaux. La mémoire
ne peut alors dépendre de la seule cible commune.

## Résultats principaux

| Domaine | Résultat et preuve Lean |
| --- | --- |
| Exactitude, complétude productive et totalisation | Dans la grammaire positive de Share, toute représentation exacte satisfaisant `formExact` [préserve la factorisation de la totalisation par la correspondance antérieure](CompletenessTotalization/FoundationalPriority.lean#L466-L478). |
| Incomplétude en arithmétique de Heyting | Pour une même phrase G, Share construit un témoin de vérité dans le modèle standard et [exclut toute preuve interne de G ou de sa négation](ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/Undecidability.lean). |
| Théorie du latent | Les présentations compatibles des classes de futurs et des admissions, avec transport exact des témoins, fournissent une [mémoire contractuelle exacte et minimale](ConstitutiveCircularity/Latent/BehavioralMinimality.lean). |
| Alignement exact | Un [raffinement exact](ConstitutiveCircularity/Latent/ContractAlignment.lean) préserve les observations et les témoins d’autorisation. L’[exemple fini](ConstitutiveCircularity/Examples/Latent/FiniteAlignment.lean) certifie toutes les paires état latent–action atteignables. |

**Le cas de Gödel.** Les deux branches lisent respectivement le type des
témoins de vérité et celui des preuves internes de G. Les deux exécutions
autorisées de `close` produisent les mêmes événements et convergent en
mémoire réduite.
Le [contrat de clôture](ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/OperationalClosure.lean#L22-L61)
impose pourtant de distinguer leurs terminaux. Les identifier convertirait un
témoin de vérité en preuve interne de G.

Après ajout de G comme axiome, la [théorie étendue](docs/exactitude-completude-totalisation.fr.md#progression-des-théories)
prouve G et produit une nouvelle phrase indémontrable à ce stade. Pour le
contrat qui observe la phrase produite et la lecture terminale à chaque
stade, [aucune mémoire finie ne réalise exactement toute la progression](ConstitutiveCircularity/Instances/Godel/HeytingArithmetic/GodelTheoryProgressionTransversal.lean#L670-L714).

## Documentation scientifique

| Sujet | Français | English |
| --- | --- | --- |
| Fondation constitutive | [Lire](fondation.md) | [Read](foundation.md) |
| Gödel, exactitude et totalisation | [Lire](docs/exactitude-completude-totalisation.fr.md) | [Read](docs/exactness-completeness-totalization.en.md) |
| Théorie constitutive du latent | [Lire](docs/latent/theorie-constitutive-du-latent-autonome.fr.md) · [PDF](docs/latent/theorie-constitutive-du-latent-auditee.pdf) | [Read](docs/latent/constitutive-latent-theory-standalone.en.md) · [PDF](docs/latent/constitutive-latent-theory-audited.en.pdf) |
| Alignement constitutif exact | [Lire](docs/latent/alignement-constitutif-exact.fr.md) · [PDF](docs/latent/alignement-constitutif-exact.fr.pdf) | [Read](docs/latent/exact-constitutive-alignment.en.md) · [PDF](docs/latent/exact-constitutive-alignment.en.pdf) |

## Vérification formelle

Prérequis — Git, Python 3 et [Lean avec Elan](https://lean-lang.org/install/).
Le dépôt fixe la [version de Lean](lean-toolchain) et la [révision de Foundation](lakefile.toml).

```bash
git clone https://github.com/JohnDoe-collab-stack/share.git
cd share
python3 -B scripts/check-public-scope.py
python3 -B scripts/check-constructive-source.py --self-test
python3 -B scripts/check-constructive-source.py
python3 -B scripts/stratification_check.py --self-test
python3 -B scripts/stratification_check.py
lake -K 'moreLeanArgs=["-M=8192"]' build
```

La [vérification continue](.github/workflows/lean.yml) contrôle aussi les
dépendances axiomatiques et les échecs attendus.

## Organisation du dépôt

| Chemin | Contenu |
| --- | --- |
| [ConstitutiveCircularity](ConstitutiveCircularity/) | [Noyau](ConstitutiveCircularity/Foundation/), couche générique, [latent](ConstitutiveCircularity/Latent/) et [instance de Gödel](ConstitutiveCircularity/Instances/Godel/) |
| [CompletenessTotalization](CompletenessTotalization/) | Grammaire de formation et priorité de la correspondance |
| [FirstOrderCompleteness](FirstOrderCompleteness/) | Langage et calcul autonomes du premier ordre |
| [Adaptateur classique](case-studies/classical-first-order-completeness/adapter/) | Raccord isolé à Foundation |
| [Tests/Godel](Tests/Godel/) | Tests de régression de l’instance |

## Provenance et licence

L’ordre des imports suit l’ordre constitutif. Le noyau autonome et
l’instance de Gödel n’importent pas l’adaptateur classique. Lui seul
autorise les usages inventoriés de `Classical.choice`, `propext`, `Quot.sound`
et `noncomputable`.

[Provenance des sources](PROVENANCE.md) · [Rédaction par IA](AI_AUTHORSHIP.md) · [Citer le projet](CITATION.cff)

Le dépôt ne fournit actuellement aucune licence. Sa publication ne vaut
pas, à elle seule, concession de licence.
