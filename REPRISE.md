# Reprise — lot 190 certifié, IX.J.4 ; P3 acquise

## Situation actuelle
Référence publiée antérieure au lot 190 : lot 189, IX.J.3, P1/P2/P3 acquis, 34/34 objectifs, 382 modules, 3866 déclarations auditées, 5964 constantes distinctes. Commit scientifique 9d0b7b8ff6221b57d03e3d510c6bb96516994808 ; consolidation documentaire E7 publiée au commit fddf3e39d3bca0abc8fc480643f7331a182e0d0b. Voir [bilan 189](Documentation/BILANS/BILAN-189.md) et [registre 189](Documentation/ETUDES/ETUDE-189-INTEGRATION.md).

Mission018, lot 190 : IX.J.4, théorème de transfert de courant de Burton–Pemantle. P1 et P2 acquis ; 39/39 objectifs couverts, 182/182 déclarations expérimentales traitées, 172 intégrées (12 définitions, 160 théorèmes), dix remplacées par réutilisation. Réorganisation de 37 modules expérimentaux en 19 modules officiels. Classification nominative P2 rectifiée : A114/B13/C10/D45/E0.

Certification officielle 134b réussie le 19 décembre 2026 en 59 secondes : 401 modules, 3786 jobs, 4038 déclarations auditées, 6209 constantes distinctes, zéro avertissement à examiner, anomalie ou divergence ; axiomes usuels uniquement. Rapport temp/controle134-jfqrhrzd/rapport.json, SHA256 0886b951daf564003a692910524b37f9d03bd5726de9613cec95cad4eaa22d56. Agrégat des sources : 2605ac4c3f290933d0968481cad21157b221674bd444b531ca7bf289c0273876.

Patrimoine préservé : aucun module scientifique historique modifié ; 245 additions de constantes selon le différentiel officiel ; 37 sources expérimentales vérifiées par manifeste. Six nouveaux imports redondants explicites proposés au maintien. Origine externe supplémentaire ZMod.castHom.congr_simp : cause précise non établie, aucune anomalie ni divergence correspondante. Limites probatoires et réserves scientifiques documentées.

Références : [étude 190](Documentation/ETUDES/ETUDE-190-INTEGRATION.md), [bilan 190](Documentation/BILANS/BILAN-190.md), [étude 188](Documentation/ETUDES/ETUDE-188-IX-J-3-4.md), [programme IX.I–IX.L](Documentation/PROGRAMME-IX-I-L.md).

Reprise opérationnelle : I1 à I8 achevées ; P3 et autorisation distincte de publication acquises le 19 décembre 2026. I9 engagée ; préparation du commit officiel du lot 190 et publication ordinaire sur main. I10 : vérifier la concordance HEAD, origin/main et main distant, puis établir le rapport final. Ne pas répéter la certification scientifique 137 sans modification ou motif probatoire. IX.K et IX.L restent non engagées.

IX.K–IX.L non engagées. T15/T16 à long terme, T16 non algorithmique.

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
