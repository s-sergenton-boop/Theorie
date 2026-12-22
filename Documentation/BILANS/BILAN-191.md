# Bilan 191 — Mission019 — IX.K.1

Date : 22 décembre 2026.

Statut : intégration réalisée, certification favorable,
P3 approuvée le 22 décembre 2026.

Publication non autorisée au stade préparatoire.

## 1. Objet

Intégration officielle des réseaux euclidiens entiers
de cycles et de coupures, des bases fondamentales,
des matrices de Gram et des covolumes.

Périmètre limité à IX.K.1.

Aucune anticipation de IX.K.2, IX.K.3 ou IX.K.4.

## 2. Patrimoine expérimental

P2 acquise : 21 objectifs sur 21.

Les trois sources expérimentales sont conservées :

- Mission019A.lean ;
- Mission019BC.lean ;
- Mission019M.lean.

Le patrimoine expérimental comprend 272 déclarations.

Classification approuvée :

| Catégorie | Effectif |
|---|---:|
| A — Intégration directe | 184 |
| B — Adaptation ou mutualisation | 35 |
| C — Exclusion motivée | 5 |
| D — Auxiliaires conservés | 48 |
| E — Réserves | 0 |

Les 35 déclarations B ont reçu une orientation :
21 redistributions physiques et 14 conservations motivées.

Les neuf généralisations correctives approuvées
sont préservées, notamment pour les réseaux
non connexes et les situations dégénérées.

## 3. Implantation officielle

| Module | Déclarations | Constantes inspectées |
|---|---:|---:|
| Fondations.EuclideanIntegralLattices | 23 | 47 |
| Graphes.EuclideanIncidenceLattices | 55 | 77 |
| Graphes.FundamentalIntegralBases | 81 | 120 |
| Graphes.IncidenceLatticeGram | 31 | 37 |
| Graphes.IncidenceLatticeCovolume | 28 | 38 |
| Certification.IncidenceLatticeMetric | 49 | 67 |
| Total | 267 | 386 |

Les 267 déclarations explicites comprennent
205 théorèmes, 56 définitions, 3 abréviations
et 3 instances.

Le registre exhaustif figure dans
[ETUDE-191-INTEGRATION](../ETUDES/ETUDE-191-INTEGRATION.md).

## 4. Environnement

- Lean : 4.33.1.
- Commit Lean : 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- Mathlib : 0df444a360eaa60ab8c11dca51a86af692955474.
- Référence historique :
  b179921267bf44b52c18d302d68c23869b6e4271.

## 5. Certification consolidée

Contrôle officiel 134b exécuté par la commande 147.

Rapport : temp/controle134-62kobsvj/rapport.json.

- 407 modules.
- 3 875 tâches de compilation.
- 858 imports.
- 54 redondances signalées.
- 4 038 déclarations de la sélection historique auditées.
- 6 595 constantes distinctes inspectées.
- Aucun avertissement historique à examiner.
- Aucune anomalie.
- Aucune divergence.
- Code retour nul.
- Intégrité des 407 sources après certification.

La sélection historique de 4 038 déclarations
est distinguée de l'inspection formelle globale.

## 6. Couverture complémentaire de Mission019

Commandes 149 et 150 :

- 267 correspondances uniques sur 267 attendues.
- Aucune correspondance non résolue.
- Aucune différence de nature.
- Aucune des cinq exclusions C réintroduite.
- 386 constantes inspectées dans les six modules.
- 325 théorèmes, 56 définitions, 5 abréviations.
- 6 constantes privées.
- 267 constantes localisées.
- 3 instances, comptées comme attribut supplémentaire.

Axiomes rencontrés :

| Axiome | Constantes concernées |
|---|---:|
| Classical.choice | 332 |
| Quot.sound | 363 |
| propext | 376 |

Aucun axiome non usuel détecté.

## 7. Conservation historique

Le patrimoine inspecté passe de 6 209 à 6 595
constantes distinctes, soit 386 additions.

Aucune constante historique supprimée.
Aucune modification axiomatique détectée.
Aucune différence de type ou de corps signalée
par la comparaison de la commande 150.

La portée de cette dernière comparaison dépend
des champs d'empreintes disponibles dans l'inventaire.

Les fichiers anomalies.json, ecarts.json et
origines.json sont identiques à ceux du lot 190.

Les imports directs historiques sont conservés,
selon la vérification complémentaire 151.

## 8. Redondances d'imports

Huit imports redondants supplémentaires ont été
identifiés dans les nouveaux modules.

Leur conservation explicite est proposée pour
la lisibilité des dépendances et la stabilité
des sources certifiées.

Cette décision organisationnelle reste soumise à P3.

## 9. Proposition P3

Proposition favorable à l'approbation de
l'intégration officielle de Mission019 et de IX.K.1.

Aucune réserve scientifique issue de P2.

La décision organisationnelle concernant les
huit imports redondants est soumise à approbation.

La publication constitue une opération distincte,
nécessitant une autorisation explicite.

## 10. Justificatifs

### Redondances identifiées

- `Certification.IncidenceLatticeMetric` : `Reseaux.ElementaryTwoPole`
- `Graphes.EuclideanIncidenceLattices` : `Graphes.GroundedIncidenceLattices`
- `Graphes.EuclideanIncidenceLattices` : `Graphes.IncidenceDuality`
- `Graphes.EuclideanIncidenceLattices` : `Graphes.IntegerIncidenceLattices`
- `Graphes.EuclideanIncidenceLattices` : `Reseaux.EdgeReorientation`
- `Graphes.FundamentalIntegralBases` : `Graphes.TreeDuality`
- `Graphes.FundamentalIntegralBases` : `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`
- `Graphes.FundamentalIntegralBases` : `Reseaux.RootedSelections`

### Empreintes SHA-256

```
d4224cf07245edde523235d12aa711a031333fdc31de333242cc41c50d671ec0  temp/controle134-62kobsvj/rapport.json
90197f4a1da43bf9c8c47c0d3aabbaf29e2ba4ea36f0b5691608a032deef2634  temp/controle134-62kobsvj/inventaire.jsonl
84d3d1714eebb51d889650d4e745ecbec5e805f9321770c683b832ee645a3294  temp/controle134-62kobsvj/imports.json
ca3d163bab055381827226140568f3bef7eaac187cebd76878e0b63e9e442356  temp/controle134-62kobsvj/anomalies.json
7d885f4c234da82e9472b6aa558882334c8c4c315dd5459ace546a5b18b18a11  temp/controle134-62kobsvj/ecarts.json
3152fbd6da442f387d1a3d793c4869c5406de7415da44b1a83d43091a09db40b  temp/controle134-62kobsvj/origines.json
abeb2da37945f366e6b970a9d1798b29d1be9f722cdbdea0a2dd1ec2c9c8eacd  temp/mission019-149-fN9cz9Ma/attendus.tsv
6b7ecb68c1d1008240dc8dcd2fbf81734913e89422bd22a35c9c464cfd5c8c93  temp/mission019-149-fN9cz9Ma/mission019.jsonl
44cc0371401e596c37491fa65f149c5e51a9a93c77f20d88ee038c8a3728e091  temp/mission019-149-fN9cz9Ma/correspondances.tsv
```

## 11. Approbation P3 — Mission019 — lot 191

Décision acquise le 22 décembre 2026.

La proposition P3 du présent bilan est approuvée,
y compris la conservation des huit imports redondants.

La phase 5 est définitivement validée.

Le lot 191 constitue la nouvelle référence
scientifique approuvée.

Phase 6.1 autorisée.
Publication non autorisée à la date de P3.

Cette décision finale prévaut sur les mentions
préparatoires antérieures du présent bilan.

## 12. Autorisation de publication — Mission019 — lot 191

Autorisation explicite acquise le 22 décembre 2026.

Le dossier final de phase 6.1 et le périmètre
des 18 fichiers sont approuvés.

Phase 6.2 acquise ; phase 6.3 autorisée.

Le lot 191 est destiné à la publication officielle
sur origin/main.

Les sources Lean certifiées demeurent inchangées.

La publication effective sera établie par le
commit, le push et la vérification distante.

Les mentions antérieures de non-autorisation
correspondent aux étapes préparatoires.

## Publication effective — Mission019 — lot 191

Publication scientifique confirmée le 22 décembre 2026
à 01:14:41 UTC sur origin/main.

Commit scientifique officiel :
a862093be81d9f6ce37945c8e2ae92c601bada0c.

Concordance locale et distante vérifiée.
Le lot 191 devient la référence scientifique publiée.
Le lot 190 est conservé comme référence historique.

P1, P2 et P3 acquises.
21 objectifs validés, 267 déclarations intégrées,
407 modules et 6595 constantes distinctes inspectées.
Les 272 déclarations expérimentales sont préservées.

Aucune modification des sources certifiées.
Aucun engagement de IX.K.2–IX.K.4 ni de IX.L.

Les mentions antérieures de publication en attente
décrivent les étapes précédant le push officiel.
