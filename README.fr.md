# Constitutive Circularity — noyau public et instance Gödel

[![Compilation Lean et contrôles formels](https://github.com/JohnDoe-collab-stack/share/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/JohnDoe-collab-stack/share/actions/workflows/lean.yml)

Ce dépôt est le dépôt public de partage du projet
`constitutive-circularity`. Il permet de partager une partie autonome et
vérifiable du travail sans publier l’ensemble du dépôt de développement.

Dans son état actuel, ce dépôt partage le noyau, la couche générique et notre
travail formel autour de Gödel.

## Documentation scientifique sur Gödel

- **[Lire le document en français : Exactitude, complétude et totalisation](docs/exactitude-completude-totalisation.fr.md)**
- **[Read the English document: Exactness, completeness, and totalization](docs/exactness-completeness-totalization.en.md)**

## Fondation constitutive

- **[Lire le document fondateur en français : Critères d’une fondation constitutive](fondation.md)**
- **[Read the foundational document in English: Criteria for a Constitutive Foundation](foundation.md)**

Le périmètre publié comprend exclusivement :

- le noyau constructif et la couche générique de la théorie ;
- la théorie générique de l’exactitude, de la complétude productive et de la
  totalisation ;
- l’instance de Gödel, y compris l’instanciation en arithmétique de Heyting et
  les obstructions bilatérales de production ;
- le raccord classique de complétude du premier ordre strictement isolé ;
- les tests, documents et contrôles nécessaires à ces résultats.

## Résultat central publié

La contribution distingue trois niveaux : exactitude relationnelle,
complétude productive et totalisation. La correspondance exacte est constituée
avant la totalisation qui la consomme. Une lecture inverse peut retrouver le
contenu de cette correspondance sans devenir rétroactivement sa source.

Dans la grammaire positive formalisée, toute représentation exacte qui
satisfait `formExact` conserve cette factorisation par la correspondance
antérieure. Le cas complet réalise la totalisation ; le cas gödelien construit
positivement l’obstruction lorsque la production requise est impossible.

## Organisation

```text
ConstitutiveCircularity/Foundation        noyau positif et transports exacts
ConstitutiveCircularity/...               couche générique
ConstitutiveCircularity/Instances/Godel   unique instance publiée
CompletenessTotalization                  théorie générique de formation
FirstOrderCompleteness                    langage autonome du cas complet
case-studies/classical-first-order-completeness/adapter
                                           frontière classique isolée
Tests/Godel                               régressions de l’instance
```

L’ordre des imports est l’ordre constitutif de la théorie. Le contrôle de
portée refuse toute autre instance, tout import local manquant, tout cycle et
toute inversion textuelle entre imports directs.

## Reproduction

Lean est fixé par `lean-toolchain` et la dépendance Foundation par révision.

```bash
lake update
python3 -B scripts/check-public-scope.py
python3 -B scripts/check-constructive-source.py --self-test
python3 -B scripts/check-constructive-source.py
python3 -B scripts/stratification_check.py --self-test
python3 -B scripts/stratification_check.py
lake -K 'moreLeanArgs=["-M=8192"]' build
```

Le raccord classique est la seule frontière autorisant localement
`Classical.choice`, `propext`, `Quot.sound` et les sélections `noncomputable`
inventoriées. Aucun module autonome du noyau ou de l’instance Gödel ne peut
l’importer.

## Provenance

Cette publication est extraite sans modification des sources Lean depuis le
commit signé `f3dde612df73358764514b60c6a271dd9e1da6bd` du dépôt de
développement. La liste exacte des exclusions et la révision source sont
consignées dans [PROVENANCE.md](PROVENANCE.md).

La provenance de génération est décrite dans [AI_AUTHORSHIP.md](AI_AUTHORSHIP.md).
Le dépôt ne contient actuellement aucune licence d’utilisation ; sa mise en
ligne publique ne constitue pas, à elle seule, une concession de licence.
