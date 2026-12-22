# Theorie — navigation actuelle

- [REPRISE.md](REPRISE.md) — reprise scientifique.
- [METHODOLOGIE.md](METHODOLOGIE.md) — mission originale et protocole.
- [THEOREMES.md](THEOREMES.md) — registre actuel et domaines.
- [DEFINITIONS.md](DEFINITIONS.md) — choix conceptuels.
- [BIBLIOGRAPHIE.md](BIBLIOGRAPHIE.md) — références et lectures.
- [EVOLUTIONS.md](EVOLUTIONS.md) — plan méthodologique.
- [Documentation/](Documentation/LISTING.md) — décisions, état de référence, études, bilans et théorèmes détaillés.
- Archives/ (archive locale : `Archives/LISTING.md`) — état documentaire figé et empreintes.
- [Verifier.sh](Verifier.sh) — compilation et audit adaptés à 161.
- [lean-toolchain](lean-toolchain), [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [.gitignore](.gitignore) — configuration Lake adaptée aux huit bibliothèques ; versions inchangées.
- temp/ — journaux et fichiers temporaires locaux (non transmis) ; conserver LISTING et journaux utiles.
- .lake/ — cache local persistant et dépendances partagées (non transmis ; ne pas modifier).

- [Outils/](Outils/LISTING.md) — inventaire et contrôle consolidé validés depuis 134b.

## Sources Lean — lot 192 certifié, P3 acquise

- [Fondations/](Fondations/LISTING.md) — 37 modules.
- [Graphes/](Graphes/LISTING.md) — 56 modules.
- [Reseaux/](Reseaux/LISTING.md) — 137 modules.
- [Pavages/](Pavages/LISTING.md) — 37 modules.
- [Interfaces/](Interfaces/LISTING.md) — 54 modules.
- [Constructions/](Constructions/LISTING.md) — 19 modules.
- [Exemples/](Exemples/LISTING.md) — 50 modules.
- [Certification/](Certification/LISTING.md) — 24 modules.

## État validé 187 — IX.J.2

[Registre scientifique exhaustif](Documentation/ETUDES/ETUDE-187-INTEGRATION.md) ; [bilan 187](Documentation/BILANS/BILAN-187.md). Certification technique acquise, P3 approuvée. Publication 187 confirmée ; référence scientifique antérieure.

## Lot 189 validé — IX.J.3

[Étude d’intégration 189](Documentation/ETUDES/ETUDE-189-INTEGRATION.md) : 34 objectifs couverts, 27 nouveaux modules, 323 déclarations explicites conservées. Certification globale : 382 modules, 3866 déclarations auditées, 5964 constantes distinctes ; aucun avertissement, aucune anomalie ni divergence. P3 acquise ; IX.J.4 non engagée.

## Lot 190 intégré et certifié — IX.J.4

[Étude d’intégration 190](Documentation/ETUDES/ETUDE-190-INTEGRATION.md) ; [bilan 190](Documentation/BILANS/BILAN-190.md).

Théorème de transfert de courant de Burton–Pemantle : 39 objectifs couverts, 19 nouveaux modules, 172 déclarations explicites intégrées (12 définitions et 160 théorèmes), dix déclarations expérimentales remplacées par réutilisation.

Certification globale : 401 modules, 4038 déclarations auditées, 6209 constantes distinctes ; axiomes usuels uniquement, aucun avertissement à examiner, aucune anomalie ni divergence.

P1, P2 et P3 acquis ; P3 approuvée le 19 décembre 2026. À cette date, le lot 190 constituait la référence scientifique approuvée ; le lot 189 complété par E7 demeurait la dernière référence publiée. Publication du lot 190 explicitement autorisée le 19 décembre 2026 ; concordance distante à vérifier après publication. IX.K–IX.L restent prévisionnelles et non engagées.

## Mission019 — intégration 191

IX.K.1 — intégration compilée, certifiée et approuvée en P3.

- [Fondements euclidiens entiers](Fondations/EuclideanIntegralLattices.lean)
- [Réseaux euclidiens d'incidence](Graphes/EuclideanIncidenceLattices.lean)
- [Bases fondamentales entières](Graphes/FundamentalIntegralBases.lean)
- [Matrices de Gram](Graphes/IncidenceLatticeGram.lean)
- [Covolumes intrinsèques](Graphes/IncidenceLatticeCovolume.lean)
- [Certification métrique](Certification/IncidenceLatticeMetric.lean)
- [Étude scientifique IX.K](Documentation/ETUDES/ETUDE-191-IX-K.md)
- [Registre d'intégration 191](Documentation/ETUDES/ETUDE-191-INTEGRATION.md)

267 déclarations explicites dans six nouveaux modules.
Au stade préparatoire, le lot 190 demeurait la référence scientifique approuvée.


## Approbation P3 — Mission019 — lot 191

État historique du lot 191 au 22 décembre 2026 :

IX.K.1 intégrée, certifiée et approuvée en P3.

407 modules ; 4038 déclarations de la sélection
historique auditée ; 6595 constantes distinctes
inspectées.

Mission019 : 267 déclarations intégrées,
386 constantes inspectées, aucune anomalie
ni divergence.

Lot 191 : référence scientifique approuvée.

Phase 6.1 autorisée ; publication non autorisée à la date de P3.

Cette actualisation prévaut sur les mentions
préparatoires antérieures relatives au lot 191.


Dernière référence publiée avant Mission019 : lot 190.
Concordance distante confirmée le 22 décembre 2026.
Lot 191 approuvé localement à la date de P3, avant autorisation de publication.

## Autorisation de publication — Mission019 — lot 191

Autorisation acquise le 22 décembre 2026.

Lot 191 : référence scientifique approuvée et
autorisée à la publication sur origin/main.

Phase 6.1 approuvée ; phase 6.2 acquise ;
phase 6.3 autorisée.

À la date de cette autorisation, la publication effective restait à confirmer.
Les mentions préparatoires antérieures sont historiques.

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
À cette étape historique du lot 191, IX.K.2–IX.K.4 et IX.L restaient non engagées.

Les mentions antérieures de publication en attente
décrivent les étapes précédant le push officiel.

## Lot 192 — État local courant

IX.K.2 intégrée et certifiée ; P3 acquise le 22 décembre 2026. Référence publiée : lot 191.

- [Registre patrimonial 192](Documentation/ETUDES/ETUDE-192-INTEGRATION.md).
- [Bilan de certification 192](Documentation/BILANS/BILAN-192.md).
