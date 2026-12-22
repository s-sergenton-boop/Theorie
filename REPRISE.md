# Reprise — Théorie

## Situation scientifique et opérationnelle

Référence scientifique : lot 192, Mission020, IX.K.2, intégrée, certifiée et approuvée en P3 le 22 décembre 2026. Publication effective le même jour : commit scientifique `08d47be17458d0eda6009b70abde209f44902540`. Concordance locale et distante vérifiée.

IX.K.2 : circuits et cocircuits signés, décompositions conformes des réseaux entiers de cycles et de coupures, indécomposabilité. 20/20 objectifs couverts ; 238/238 correspondances patrimoniales ; 240/240 déclarations intégrées couvertes par la certification, dont 215 publiques et 25 privées.

Arbitrages à préserver : E6 distingue minimum des coupures non vides et connectivité par arêtes ; F1 distingue réseau nul et facteurs indécomposables non nuls ; F6 traite les partitions séparatrices de circuits, identification matroïdale générale différée à IX.L.2 ; E3 concerne la parité des degrés indexés, non un parcours eulérien global ; B27 traite explicitement les ponts.

IX.K.3, IX.K.4 et IX.L non engagées. Le [programme scientifique approuvé](Documentation/PROGRAMME-IX-I-L.md) et l’[étude IX.K](Documentation/ETUDES/ETUDE-191-IX-K.md) définissent le cadre prévisionnel, sans autorisation automatique de nouvelles implantations. T15 et T16 demeurent des objectifs à long terme ; T16 ne se réduit pas à une énumération algorithmique.

Sources de suivi : [bilan 192](Documentation/BILANS/BILAN-192.md), [registre d’intégration 192](Documentation/ETUDES/ETUDE-192-INTEGRATION.md).

## Référence certificative

Dernier contrôle officiel 134b : 22 décembre 2026, 14:33:24 UTC. 414 modules, 3890 jobs Lake, 4038 déclarations de la sélection historique, 6938 constantes distinctes inspectées. Aucun axiome non usuel, aucune anomalie, divergence ou alerte à examiner. 23 signalements d’origine et 57 redondances d’importation qualifiés.

Rapport local : `temp/controle134-cln7017w/rapport.json`.

SHA-256 : `2a0a366d45b8e207536ff422543ef809bf72b48c830e8275960fce63c3bafb96`.

Agrégat des sources certifiées : `a41f061e3bd5c22f2cadd5806ca3fdd31aed3dde9f102f3d10eee33509d221b9`.

Conservation historique : 6595/6595 constantes antérieures préservées, aucune disparition ni modification de type, corps normalisé ou axiomes ; 343 constantes nouvelles distinctes ; deux changements d’attribution d’origine qualifiés.

Le pointeur `temp/dernier-controle.json` identifie le rapport officiel. Ses quatorze pièces ont été vérifiées par empreintes. L’outil officiel `Outils/theorie.py` propose les fonctions etat, chercher, imports et diff ; etat contrôle les empreintes sans relancer Lean. Les pièces publiques de `Documentation/Audit/` correspondent à un état antérieur (lot 190), et ne doivent pas être confondues avec le dernier rapport local.

Les écarts documentaires, techniques ou d’outillage postérieurs à une certification doivent être distingués des écarts de sources scientifiques. Ne pas renouveler la certification sans motif probatoire.

## Mission, autorité et méthode

Formaliser en Lean/Mathlib les théories pertinentes pour les rectangles pavables par des carrés deux à deux différents ; développer une bibliothèque générale et réutilisable.

La mission originale et les règles applicables figurent dans [METHODOLOGIE.md](METHODOLOGIE.md). Les décisions humaines et leur statut figurent dans [DECISIONS.md](Documentation/DECISIONS.md). Les choix scientifiques substantiels et changements d’orientation requièrent l’accord de l’utilisateur. L’assistant conserve son devoir de critique et son autonomie technique ordinaire dans le cadre approuvé.

Distinguer les validations conceptuelle, mathématique et formelle. Consulter la littérature et Mathlib avant formalisation ; établir les hypothèses, les cas limites et les preuves mathématiques. Les sources Lean font autorité pour les énoncés exacts et les preuves. Consulter les documents de manière ciblée, sans reproduire les études, bilans et inventaires techniques.

## Environnement et contraintes opérationnelles

- WSL/Ubuntu, `~/Theorie`. Laboratoire distinct : `~/TheorieLaboratoire`. L’utilisateur seul exécute les commandes locales. Documentation française, identifiants Lean anglais.
- Mode Instantané ; aucun basculement volontaire vers un raisonnement supérieur sans accord formel préalable. Bash exclusivement pour les commandes locales ; ni Python, ni Codex, ni Work. LeanStream et LeanBridge abandonnés.
- Commandes numérotées sur une seule ligne, retour par `2>&1 | iconv -f UTF-8 -t UTF-16LE | clip.exe`. Vérifier les statuts réels ; interrompre les opérations dépendantes en cas d’échec ; utiliser grep et find plutôt que rg.
- Lean 4.33.1 ; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Aucun changement de version ni lake update sans accord. Préserver les dépendances partagées et le cache persistant `.lake/build`.
- Architecture : Fondations, Graphes, Reseaux, Pavages, Interfaces, Constructions, Exemples, Certification. Correspondances historiques dans `Outils/Architecture161.json`. Ne pas relancer Migration161.py.
- `Verifier.sh` : compilation incrémentale par défaut ; --audit compilation et audit ; --check contrôle sans compilation ; --full reconstruction du cache local ; --clean suppression du cache local uniquement. Axiomes autorisés : propext, Classical.choice, Quot.sound.
- Regrouper les opérations compatibles ; compilation séquentielle lorsque justifiée, LEAN_NUM_THREADS=1 ; respecter les accords 116 et 125. Ne pas confondre compilation ciblée et audit global.
- Préserver les rapports, pointeurs et journaux utiles dans temp/ ; ne supprimer que les fichiers connus et devenus inutiles.

## Navigation scientifique

- [THEOREMES.md](THEOREMES.md) : acquis, hypothèses, portée et limites scientifiques.
- [DEFINITIONS.md](DEFINITIONS.md) : conventions et distinctions conceptuelles.
- [BIBLIOGRAPHIE.md](BIBLIOGRAPHIE.md) : références, lectures effectives et appréciations critiques.
- [README.md](README.md) : présentation mathématique publique.
- Études et bilans : traçabilité détaillée dans Documentation/ETUDES et Documentation/BILANS.

## Situation documentaire

Architecture documentaire approuvée le 22 décembre 2026 et mise en œuvre sans nouveau lot scientifique. Les documents actifs remplissent les fonctions définies dans METHODOLOGIE.md. Les documents retirés sont conservés dans les archives locales et dans l’historique Git. La provenance des décisions figure dans [DECISIONS.md](Documentation/DECISIONS.md). La publication des modifications documentaires locales nécessite une autorisation explicite de l’utilisateur.
