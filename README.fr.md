# Constitutive Circularity — noyau public, théorie du latent et instance Gödel

[![Compilation Lean et contrôles formels](https://github.com/JohnDoe-collab-stack/share/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/JohnDoe-collab-stack/share/actions/workflows/lean.yml)

Ce dépôt est le dépôt public de partage du projet
`constitutive-circularity`. Il permet de partager une partie autonome et
vérifiable du travail sans publier l’ensemble du dépôt de développement.

Dans son état actuel, ce dépôt partage le noyau, la couche générique, la
théorie constitutive autonome du latent et de l’alignement exact, ainsi que
notre travail formel autour de Gödel.

## Documentation scientifique sur Gödel

- **[Lire le document en français : Exactitude, complétude et totalisation](docs/exactitude-completude-totalisation.fr.md)**
- **[Read the English document: Exactness, completeness, and totalization](docs/exactness-completeness-totalization.en.md)**

## Fondation constitutive

- **[Lire le document fondateur en français : Critères d’une fondation constitutive](fondation.md)**
- **[Read the foundational document in English: Criteria for a Constitutive Foundation](foundation.md)**

## Théorie constitutive du latent et alignement exact

- **[Lire la théorie autonome du latent en français](docs/latent/theorie-constitutive-du-latent-autonome.fr.md)**
- **[Read the standalone latent theory in English](docs/latent/constitutive-latent-theory-standalone.en.md)**
- **[Lire le document d’alignement constitutif exact en français](docs/latent/alignement-constitutif-exact.fr.md)**
- **[Read the exact constitutive alignment document in English](docs/latent/exact-constitutive-alignment.en.md)**
- **[PDF français : théorie constitutive auditée du latent](docs/latent/theorie-constitutive-du-latent-auditee.pdf)**
- **[PDF français : alignement constitutif exact](docs/latent/alignement-constitutif-exact.fr.pdf)**
- **[PDF anglais : théorie constitutive auditée du latent](docs/latent/constitutive-latent-theory-audited.en.pdf)**
- **[PDF anglais : alignement constitutif exact](docs/latent/exact-constitutive-alignment.en.pdf)**

L’exemple fini associé est publié sous
`ConstitutiveCircularity.Examples.Latent`. Il construit deux raffinements
latents réellement distincts d’un même contrat, distingue la fidélité
comportementale de la commutation dynamique, expose les obstructions par
collision d’entrée et par admissions proof-relevant, puis produit des reçus
exhaustifs d’alignement fini.

Le périmètre publié comprend exclusivement :

- le noyau constructif et la couche générique de la théorie ;
- la théorie constitutive autonome du latent, l’alignement exact et leur
  exemple constructif fini ;
- la théorie générique de l’exactitude, de la complétude productive et de la
  totalisation ;
- l’instance de Gödel, y compris l’instanciation en arithmétique de Heyting et
  les obstructions bilatérales de production ;
- le raccord classique de complétude du premier ordre strictement isolé ;
- les tests, documents et contrôles nécessaires à ces résultats.

## Résultat latent publié

Un contrat de continuations détermine d’abord les distinctions
comportementales et les admissions proof-relevant. Lorsque les présentations
comportementales et d’admission requises sont fournies positivement, la
théorie construit une mémoire contractuelle exacte et minimale. Un système
latent est exactement aligné lorsque sa dynamique atteignable raffine cette
mémoire : l’encodage et la prédiction commutent avec la projection
contractuelle, les exécutions conservent leurs outcomes et leurs témoins
d’admission, et les transformations fidèles ne peuvent fusionner les
distinctions séparées par le contrat.

La couche finie transforme ces obligations en certificat exhaustif sur toutes
les paires latent-action atteignables. L’exemple publié réalise
constructivement cette chaîne ; il ne constitue ni un benchmark statistique,
ni une architecture apprise, ni un jeu de poids, de données ou
d’entraînement.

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
ConstitutiveCircularity/Latent             théorie constitutive du latent et alignement
ConstitutiveCircularity/Examples/Latent    réalisation constructive finie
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

Le corpus public initial et l’extension latente conservent la provenance
octet par octet de leurs révisions de développement signées respectives. Les
révisions exactes, les changements d’intégration propres à l’export, l’origine
des documents et les exclusions de publication sont consignés dans
[PROVENANCE.md](PROVENANCE.md).

La provenance de génération est décrite dans [AI_AUTHORSHIP.md](AI_AUTHORSHIP.md).
Le dépôt ne contient actuellement aucune licence d’utilisation ; sa mise en
ligne publique ne constitue pas, à elle seule, une concession de licence.
