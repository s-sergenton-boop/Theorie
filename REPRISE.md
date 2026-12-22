# Reprise — Mission020 — IX.K.2 publiée

## Situation actuelle

Lot 192, Mission020, IX.K.2 : P1 et P2 acquises ; intégration officielle et certification réussies. 20/20 objectifs couverts. P3 acquise le 22 décembre 2026. Publication effective le 22 décembre 2026.

238 déclarations expérimentales préservées : 215 conservations nominatives, 17 renommages, 6 substitutions ; 8 déclarations supplémentaires. Sept nouveaux modules, 240 déclarations intégrées, dont 215 publiques et 25 privées. Correspondances patrimoniales 238/238 ; couverture explicite de certification 240/240.

Certification officielle 134b : 414 modules, 3890 jobs, 4038 déclarations de la sélection historique auditées, 6938 constantes distinctes inspectées. 345 constantes attribuées aux sept nouveaux modules. Aucun axiome non usuel, aucune anomalie ni divergence. Deux nouveaux signalements d’origine concordants ; trois imports redondants conservés intentionnellement. Aucun avertissement à examiner.

Rapport : temp/controle134-cln7017w/rapport.json. SHA256 2a0a366d45b8e207536ff422543ef809bf72b48c830e8275960fce63c3bafb96.

[Bilan 192](Documentation/BILANS/BILAN-192.md), [registre 192](Documentation/ETUDES/ETUDE-192-INTEGRATION.md).

Référence publiée : lot 191, Mission019, IX.K.1, 21/21 objectifs. Commit scientifique a862093be81d9f6ce37945c8e2ae92c601bada0c ; clôture documentaire 0e7ee850372c910cf0018da1b73cff4cd3330ce6. Publication et concordance acquises. [Bilan 191](Documentation/BILANS/BILAN-191.md).

[Programme IX.I–IX.L](Documentation/PROGRAMME-IX-I-L.md), [étude IX.K](Documentation/ETUDES/ETUDE-191-IX-K.md). 77 objectifs A–M approuvés. IX.K.3, IX.K.4 et IX.L non engagées. T15/T16 à long terme ; T16 non algorithmique.

Résolutions Mission020 : E6 distingue minimum des coupures non vides et connectivité par arêtes ; F1 distingue réseau nul et facteurs indécomposables non nuls ; F6 traite les partitions séparatrices de circuits, identification matroïdale générale différée à IX.L.2. E3 : parité des degrés indexés, non parcours eulérien global. B27 : preuve consolidée, ponts explicitement traités.

Ne pas répéter la certification sans motif probatoire. Phase 6 achevée ; publication et concordance acquises. Ne pas répéter la certification sans motif probatoire.

## Mission et autorité
Formaliser en Lean/Mathlib les théories pertinentes pour les rectangles pavables par des carrés deux à deux différents ; bibliothèque générale, pas seulement énumération. Lire la mission originale et les directives dans [METHODOLOGIE.md](METHODOLOGIE.md), qui priment sur toute synthèse. L’utilisateur garantit et supervise le projet ; choix scientifiques substantiels et conventions soumis à son accord ; autonomie technique ordinaire, devoir de critique et signalement des erreurs. Voir [DECISIONS](Documentation/DECISIONS.md).

## Méthode et contraintes
Littérature avant formalisation : pages réellement lues, pistes distinctes, variantes et cas limites, API Mathlib verrouillée. Pas de conjecture ou définition tirée de simulations. Énoncés et preuves mathématiques avant Lean ; calcul exact des exemples. Trois validations distinctes, compilation ≠ adéquation. Relire hypothèses, quantificateurs, vacuité et fidélité ; aucun sorry ni axiome non usuel. Accord 125 : validité immédiatement, généralité selon pertinence, style groupé à la clôture, relecture scientifique, compilation et audit global, zéro avertissement projet sans désactivation de linter ni dégradation des énoncés ou de la lisibilité.

## Environnement et échanges
- WSL/Ubuntu, ~/Theorie ; laboratoire ~/TheorieLaboratoire. Utilisateur seul exécutant local ; documentation française, identifiants Lean anglais. Mandat actuel : Instant, sans escalade volontaire ; décomposer et demander arbitrage si nécessaire. Bash uniquement pour les nouvelles commandes locales, pas de nouveau script Python, Codex ou Work. Signaler les outils internes employés.
- Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Aucun lake update ni changement de versions sans accord. .lake/packages est un répertoire de liens individuels ; ne pas modifier/nettoyer les dépendances partagées. .lake/build cache local persistant ; Replayed = cache.
- Architecture 161 : Fondations, Graphes, Reseaux (GroupesCritiques), Pavages, Interfaces, Constructions, Exemples, Certification. [Plan](Documentation/ARCHITECTURE-161.md), [navigation](LISTING.md), Outils/Architecture161.json. Espaces de noms historiques conservés. Contrôle officiel : python3 Outils/theorie.py controle ; ne pas relancer Migration161.py.
- Verifier.sh : build incrémental par défaut ; --audit build + audit ; --check contrôle sans compiler ; --full reconstruction cache local ; --clean suppression du cache local uniquement. Axiomes autorisés : propext, Classical.choice, Quot.sound. Audit lit #print axioms + cinq noms de Basic ; sélection historique non exhaustive.
- Commandes Bash numérotées, fournir systématiquement la commande à exécuter. Retour par 2>&1 | iconv -f UTF-8 -t UTF-16LE | clip.exe. Vérifier les statuts réels, arrêter les opérations dépendantes en cas d’échec ; utiliser grep/find plutôt que rg.
- Lots 150–200 déclarations si pertinent, sans quota imposé. Regrouper les étapes compatibles ; compiler séquentiellement (LEAN_NUM_THREADS=1), poursuivre les indépendantes si échec, corriger ensemble, audit global unique après succès. Pas de nouvelle approbation par lemme. Build ciblé ≠ validation globale.
- temp : ne nettoyer que les fichiers connus, conserver LISTING et journaux utiles. LISTING succinct par répertoire de travail, hors dépendances externes. REPRISE strictement <10000 caractères, cible 6000–8000. METHODOLOGIE inchangée.

## Carte scientifique historique
A–V : pavages parfaits, rationalité, normalisation primitive, simplicité, réseaux indexés, dualité et cartes planes. Minimum parfait non trivial 9 ; 32×33 ordre9 et 112×112 ordre21 certifiés parfaits, primitifs et simples ; minimalité et unicité de 112×112 non établies. Hypothèses et limites dans THEOREMES et les registres thématiques.
VI : reconstruction électrique et géométrique indexée, sans bijection générale ([bilan 127](Documentation/BILANS/BILAN-127.md)). VII : rapport rationnel positif, existence parfaite non triviale et évitement des tailles prescrites, sans classification des ordres ni simplicité ([bilan 132](Documentation/BILANS/BILAN-132.md)).

## Acquis IX
- IX.E : k=m PGCD(w,h), τ=mw, F=mh ; dénominateurs exacts, groupe critique, index m, Smith, quotient polaire invariant par complétion, ordre w+h ; cycles/coupures entiers et dualité. [Bilan 153](Documentation/BILANS/BILAN-153.md).
- IX.G : naturalité et dualité marquées, quotients polaires communs (ZMod 2,336,1), réorientation, changement de sol, réindexation ; pas d’indépendance générale de présentation. [Bilan 159](Documentation/BILANS/BILAN-159.md).
- IX.H : rang graphique, bases, suppression-contraction, Tutte et dualité. [Bilan 169](Documentation/BILANS/BILAN-169.md).
- IX.I : transferts Z, transpedances A=τZ, formes bilinéaires, indépendance du sol, Woodbury, rang un, contraction, mineurs d’ordre deux. PGCD intrinsèque m des |J|, dénominateur exact τ/m, index polaire m ; k=PGCD(τ,F)=m*d, k|m², d|m. B02 6.16–6.21 sous exclusions explicites ; triangle de complexité 3 impose de qualifier 6.21. [Bilan 183](Documentation/BILANS/BILAN-183.md).
- IX.J.1 : 58/58 objectifs, transferts pondérés ; [bilan 185](Documentation/BILANS/BILAN-185.md). IX.J.2 : arbres et forêts pondérés, mineurs principaux, [bilan 187](Documentation/BILANS/BILAN-187.md).
- IX.J.3 : Chaiken pondéré non dirigé sur anneau commutatif quelconque, sans positivité, connexité ou inversibilité requises pour le théorème général. Cofacteurs forestiers, inverse totalisé, critère d’inversibilité, transferts, séparation indépendante de l’ancrage. Les interprétations physiques conservent leurs hypothèses. Certificats directs distincts des spécialisations. Cas dirigé général différé.

- IX.J.4 : Burton–Pemantle, matrices Z, Y = CZ et P = DZD, projections et espaces, preuve polynomiale multivariée, mineurs principaux, identité entière uniforme, prescriptions mixtes, conséquences structurelles et six certificats exacts. Portées H7, J5, J7 et K7 précisées dans l’étude 190 ; certification acquise, P3 acquise.

Navigation : [THEOREMES](THEOREMES.md), [DEFINITIONS](DEFINITIONS.md), [BIBLIOGRAPHIE](BIBLIOGRAPHIE.md), [état de référence](Documentation/ETAT-REFERENCE.md), [reprise historique 159](Documentation/REPRISE-159.md).

## Publication effective — Lot 192

22 décembre 2026. Commit scientifique 08d47be17458d0eda6009b70abde209f44902540. Push sans forçage réussi ; concordance HEAD local, origin/main et HEAD distant vérifiée par la commande 098, statut 0. Sept sources certifiées intactes. Phase 6 achevée. IX.K.3, IX.K.4 et IX.L non engagées.
