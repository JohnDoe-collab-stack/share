# Rapport Readback de l’alignement constitutif exact

## Périmètre

Le Readback indépendant porte exactement sur les quatre modules ajoutés pour
l’alignement constitutif exact :

- `ConstitutiveCircularity.Latent.ContractAlignment` ;
- `ConstitutiveCircularity.Latent.FiniteAlignmentCertificate` ;
- `ConstitutiveCircularity.Latent.AlignmentTransformation` ;
- `ConstitutiveCircularity.Examples.Latent.FiniteAlignment`.

La clôture de dépendances complète contient 52 unités, 558 déclarations et ne
présente ni omission ni duplication dans le ledger. La lecture indépendante
détaillée couvre les unités 44, 46, 51 et 52 : 56 déclarations publiques et
25 théorèmes. Les 25 théorèmes possèdent chacun une preuve structurée raccordée
à ses lignes Lean.

Les 48 unités amont ne sont pas déclarées relues. Elles restent visibles comme
entrées du raccord. Cette limite empêche de transformer une lecture ciblée de
la nouvelle couche en prétention de relecture intégrale du noyau.

## Contrôles effectués

Les quatre unités satisfont indépendamment le contrôle `rb.py check`. Tous les
binders publics sont comptabilisés, les dépendances entre unités sont citées
comme entrées et les signatures sont raccordées à leurs fichiers et intervalles
de lignes. L’unité des transformations comprend en outre six faits
intermédiaires typés contrôlés.

Le lecteur n’a modifié aucun fichier Lean et n’a relancé ni Lean ni Lake. Ce
Readback contrôle la propriété des preuves, les dépendances, les binders et le
sens mathématique des déclarations ; il ne remplace pas les élaborations Lean
et les audits d’axiomes exécutés séparément.

## Résultats retrouvés

La lecture indépendante confirme, dans ce périmètre :

1. l’exactitude des outcomes et le transport bilatéral des admissions après
   tout rollout fourni ;
2. la jonction d’une exécution positive, de sa projection contractuelle et de
   son terminal latent ;
3. l’inégalité des rollouts imposée par un séparateur futur ou une
   incompatibilité proof-relevant des admissions ;
4. la conservation de ces distinctions par une `Transformation` fidèle ;
5. leur transport vers les rollouts cibles seulement sous une
   `DynamicTransformation` qui fournit la commutation ;
6. l’obstruction conditionnelle de `BehavioralMinimality` et de
   `ContractAbstraction` lorsque l’équivalence future coexiste avec le
   séparateur d’admission requis ;
7. la construction positive d’un reçu exact pour chaque paire latent
   atteignable–action positivement énumérée ;
8. l’instanciation finie sur deux raffinements booléens réellement distincts,
   avec transformation d’oubli non injective et branche d’admission séparée.

## Conditions conservées

Le Readback ne transforme aucune condition d’existence en résultat
inconditionnel. Les résultats restent relatifs aux objets positivement fournis :
contrat, couverture, réalisation exacte, raffinement, exécutions, séparateurs,
transformation fidèle ou dynamique et, pour la fermeture finie, énumérations
complètes des latents atteignables et des actions.

Il confirme notamment les distinctions suivantes :

- l’exactitude observationnelle n’implique pas la commutation dynamique ;
- un séparateur d’admission n’interdit pas toute `ExactRealization` ; il force
  des mémoires projetées distinctes ;
- l’obstruction de l’abstraction comportementale requiert en plus
  `FutureEquivalent` et la couverture ;
- le certificat fini ferme son domaine positivement énuméré, pas des valeurs
  arbitraires hors de cette portée ;
- l’exemple fournit une existence finie complète, pas un théorème universel
  d’existence de toutes les structures reçues.

## Verdict

Dans les quatre nouveaux modules, le Readback retrouve exactement la chaîne
annoncée par les documents : réalisation contractuelle exacte, raffinement
latent, exécution positive, séparation produite, conservation fidèle,
commutation dynamique conditionnelle et fermeture finie éventuelle. Il ne
relève aucun affaiblissement de quantification ni aucune existence universelle
indûment revendiquée.

La fermeture scientifique du code est ainsi confirmée sur le périmètre relu.
La publication de référence reste distincte : elle exige encore un commit et
un tag signés, puis l’enregistrement de cette révision exacte dans le registre
scientifique.
