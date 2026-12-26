# Reprise — Théorie

## Situation scientifique et opérationnelle

Mission026 — E1–E7, F1–F2 et I3 : dix objectifs intégrés et certifiés. Quatre nouveaux modules et deux modules historiques enrichis. Correspondances nominatives certifiées : 194/194. Trois duplications internes supprimées. Certification officielle favorable ; P3 approuvée et publication explicitement autorisée le 26 décembre 2026. Classification individuelle P2 détaillée indisponible.

Mission025 — D3–D8 : six objectifs intégrés et certifiés. Théorème général de Whitney et spécialisation unilatérale, quatre interfaces à univers indépendants. Dix nouveaux modules, huit modules historiques enrichis et transfert patrimonial depuis NonseparatingCocircuits. Couverture expérimentale : 422/422, dont 420 déclarations intégrées et deux substitutions justifiées. R3 factorisé, R4 intégré aux modules généraux, sept contrôles complémentaires R5 réalisés. Architecture et revalidation terminale achevées. Certification officielle acquise ; P3 approuvée et publication autorisée le 25 décembre 2026.

Mission024 — C1–C6, D1–D2 et I2 : neuf objectifs intégrés et certifiés au lot 196.

Mission023 — IX.L.1 et I1 : 14/14 objectifs intégrés, certifiés et publiés. Architecture Matroides approuvée et réalisée. Construction native, transports, composantes, blocs, connexité et séparations. Certificat I1 de non-unicité graphique.

Référence Git de départ de Mission026 : lot 197, commit 813ccb4670ad56e6d3d4b630a915bb71bd49af05. Concordance locale avec origin/main constatée au démarrage ; référence distante non interrogée.

IX.K.4 : Jacobien intrinsèque, monodromie parfaite sous connexité, inverses réduit et généralisés rationnels, compatibilité avec les discriminants des coupures et des cycles, transferts, ordres et indices polaires, dualité d’incidence. Triangle M7 : cardinal et ordre trois, monodromie 2/3 modulo ℤ. Convention μ = b_N = −b_Λ. Les acquis discriminants de IX.K.3 sont maintenus.

IX.K.1–3 : patrimoine à conserver intégralement. Arbitrages antérieurs à conserver : E6 distingue minimum des coupures non vides et connectivité par arêtes ; F1 distingue réseau nul et facteurs indécomposables non nuls ; F6 traite les partitions séparatrices de circuits, identification matroïdale réalisée par Mission023 ; E3 concerne la parité des degrés indexés, non un parcours eulérien global ; B27 traite explicitement les ponts.

IX.K : 77/77 objectifs intégrés, certifiés et publiés ; orientation clôturée. IX.L : [étude 195](Documentation/ETUDES/ETUDE-195-IX-L.md), 60 objectifs approuvés. Couverture locale intégrée : 39/60, dont 13/13 IX.L.1, 14/14 IX.L.2, 9/14 IX.L.3, 0/14 IX.L.4 et 3/5 certificats. F3–F7, IX.L.4 et I4–I5 restent différés. T15 et T16 demeurent des objectifs à long terme ; T16 ne se réduit pas à une énumération algorithmique.

Sources de suivi : [bilan 196](Documentation/BILANS/BILAN-196.md), [bilan 195](Documentation/BILANS/BILAN-195.md), [bilan 194](Documentation/BILANS/BILAN-194.md), [registre 194](Documentation/ETUDES/ETUDE-194-INTEGRATION.md).

## Référence certificative

Référence officielle actuelle : contrôle 134b du 26 décembre 2026, 07:29:09 UTC. 458 modules, 8673 jobs Lake, 4830 déclarations sélectionnées, 8825 constantes distinctes inspectées. Conservation intégrale des 8585 constantes historiques ; 240 ajouts. Aucun avertissement, axiome non usuel, anomalie ou divergence. Huit pièces officielles transférées vers Documentation/Audit et vérifiées.

Rapport local de référence : `temp/controle134-fgmjjwgk/rapport.json`.

SHA-256 : `09f74b199f9b0def2b47dcaaf7313e8d5bc03ed01793627e3065065c7f5c9ee6`.


Conservation patrimoniale : 7943/7943 constantes historiques, 642 ajouts, aucune suppression ni modification de signature, type, corps, nature ou axiomes détectée. Deux changements de module justifiés par le transfert approuvé. Un nouveau signalement auxiliaire et deux redondances transitives scientifiquement justifiées.

Le pointeur `temp/dernier-controle.json` identifie le rapport officiel. Les empreintes de ses pièces ont été vérifiées. L’outil officiel `Outils/theorie.py` propose les fonctions controle, etat, chercher, imports et diff. La fonction etat contrôle les empreintes sans relancer Lean.

Les écarts documentaires postérieurs à une certification doivent être distingués des écarts de sources scientifiques. Ne pas renouveler la certification sans motif probatoire.

## Mission, autorité et méthode

Formaliser en Lean/Mathlib les théories pertinentes pour les rectangles pavables par des carrés deux à deux différents ; développer une bibliothèque générale et réutilisable.

La mission originale et les règles applicables figurent dans [METHODOLOGIE.md](METHODOLOGIE.md). Les décisions humaines et leur statut figurent dans [DECISIONS.md](Documentation/DECISIONS.md). Les choix scientifiques substantiels et changements d’orientation requièrent l’accord de l’utilisateur. L’assistant conserve son devoir de critique et son autonomie technique ordinaire dans le cadre approuvé.

Distinguer les validations conceptuelle, mathématique et formelle. Consulter la littérature et Mathlib avant formalisation ; établir les hypothèses, les cas limites et les preuves mathématiques. Les sources Lean font autorité pour les énoncés exacts et les preuves. Consulter les documents de manière ciblée, sans reproduire les études, bilans et inventaires techniques.

## Environnement et contraintes opérationnelles

- WSL/Ubuntu, `~/Theorie`. Laboratoire distinct : `~/TheorieLaboratoire`. L’utilisateur seul exécute les commandes locales. Documentation française, identifiants Lean anglais.
- Mode Instantané exclusivement. Commandes locales sous Bash ; aucun nouveau script Python pour Mission026, invocation du dispositif officiel existant par python3 autorisée. Ni Codex, ni Work, ni LeanStream, ni LeanBridge.
- Commandes numérotées sur une seule ligne, retour par `2>&1 | iconv -f UTF-8 -t UTF-16LE | clip.exe`. Vérifier les statuts réels ; interrompre les opérations dépendantes en cas d’échec ; utiliser grep et find plutôt que rg.
- Lean 4.37.1 ; Mathlib `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Aucun changement de version ni lake update sans accord. Préserver les dépendances partagées et le cache persistant `.lake/build`.
- Architecture : Fondations, Graphes, Matroides, Reseaux, Pavages, Interfaces, Constructions, Exemples, Certification. Correspondances historiques dans `Outils/Architecture161.json`. Ne pas relancer Migration161.py.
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

Mission026 : documents actifs actualisés après certification, sans modification des sources certifiées ni nouveau registre permanent. P3 approuvée ; publication autorisée, vérification distante finale attendue. Aucune mission suivante engagée.
