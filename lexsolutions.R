library(socialranking)

coalToKey <- function(S) paste0('{',paste(S,collapse=','),'}')

# &scsim; ≥
# &sc; >
# &sim; ~
# &#960; pi
applyLexAxioms <- function(pr, i, j) {
  steps <- list('<h3>Initial condition</h3>', pr)
  scores <- lexcelScores(pr, c(i,j))
  iO <- i |> as.numeric()
  jO <- j |> as.numeric()
  i <- paste(i)
  j <- paste(j)
  if(scores[j] > scores[i]) {
    tmp <- i
    i <- j
    j <- tmp
    scores <- scores[c(i,j)]
  }
  ###########
  #   IWS   #
  ###########
  k <- which(scores[[i]] != scores[[j]])[1]
  if(is.na(k)) {
    k <- 0
  }
  if(k == length(scores[[i]]) - 1) {
    steps <- append(steps, list('<h3>Step 1 &mdash; Independence from the Worst Set</h3>Does not need to be applied.'))
  } else {
    eqs <- pr$eqs
    eqs[[k+1]] <- append(eqs[[k+1]], eqs[(k+2):length(eqs)] |> unlist(recursive = FALSE))
    pr <- PowerRelation(eqs[1:(k+1)])
    steps <- append(steps, list(
      paste0('<h3>Step 1 &mdash; Independence from the Worst Set</h3>Form a union over the equivalence classes from <span class="mathstuff">&Sigma;<sub>', k+1, '</sub></span> onwards.'),
      pr
    ))
  }

  eqs <- pr$eqs

  ###########
  #   CA    #
  ###########
  htmlStr <- function(s) if(s == '{}') '&empty;' else stringr::str_replace_all(s, '[,{}]','')
  π <- createPowerset(setdiff(pr$elements, c(i, j)))
  names(π) <- sapply(π, coalToKey)

  iIndexes <- pr$elementLookup(i)
  jIndexes <- pr$elementLookup(j)
  both <- intersect(iIndexes, jIndexes)
  iIndexes <- setdiff(iIndexes, both)
  jIndexes <- setdiff(jIndexes, both)
  for(k in seq_along(jIndexes)) {
    jIndex <- jIndexes[[k]]
    iIndex <- iIndexes[[k]]
    if(jIndex[1] == length(eqs)) {
      break
    }

    iCoal <- eqs[[iIndex[1]]][[iIndex[2]]]
    jCoal <- eqs[[jIndex[1]]][[jIndex[2]]]
    Si <- setdiff(iCoal, i)
    Sj <- setdiff(jCoal, j)
    k <- which(sapply(π, function(x) identical(x, if(length(Sj) == 0) NULL else Sj)))
    if(length(k) == 0) {
      return(append(steps, list(paste0('Error: Did not find coalition ', coalToKey(Sj), ' in <span class="mathstuff">&pi;</span> (', π, ')'))))
    } else if(length(k) >= 2) {
      return(append(steps, list(paste0('Error: Found multiple coalitions ', coalToKey(Sj), ' in <span class="mathstuff">&pi;</span> (', π, ')'))))
    }

    tmp <- π[coalToKey(Si)]
    π[coalToKey(Si)] <- list(Sj)
    π[k] <- tmp
  }

  # for(k in seq_along(π)) { writeLines(paste0('π(', names(π)[k], ') = ', coalToKey(π[[k]]))) }
  for(iIndex in iIndexes) {
    S <- eqs[[iIndex[1]]][[iIndex[2]]]
    S <- setdiff(S, i)
    eqs[[iIndex[1]]][[iIndex[2]]] <- c(i, π[[coalToKey(S)]]) |> as.numeric() |> sort()
  }
  pr <- PowerRelation(eqs)
  if(all(names(π) == sapply(π, coalToKey))) {
    steps <- append(steps, '<h3>Step 2 &mdash; Coalitional Anonymity</h3>No permutation needs to be applied.')
  } else {

    steps <- append(steps, list(
      # paste0('<h3>Step 2 &mdash; Coalitional Anonymity</h3>Apply the following permutation \\(\\pi: 2^{N \\setminus \\{', i, ',', j, '\\}}\\)<br>', paste(
      #   sapply(seq_along(π), function(x) paste0('\\(\\pi(', htmlStr(names(π)[x]), ') = ', htmlStr(coalToKey(π[[x]])), '\\)')),
      #   collapse = '<br>'
      # ))
      paste0('<h3>Step 2 &mdash; Coalitional Anonymity</h3>Apply the following permutation <span class="mathstuff">&pi;: 2<sup>N\\{', i, ',', j, '}</sup></span><br><table class="mathstuff tablestuff"><tr><td>S</td><td>',
             paste(sapply(names(π), htmlStr), collapse = '</td><td>'), '</td></tr>',
             '<tr><td>&pi;(S)</td><td>', paste(sapply(π, function(x) htmlStr(coalToKey(x))), collapse = '</td><td>')
             , '</td></tr></table>'
      )
    ))
  }

  return(append(
    steps,
    list(
      pr,
      paste0('<h3>Step 3 &mdash; Check for Desirability</h3><span>Is ', i, ' more desirable than ', j, '? ', tryCatch(dominates(pr, iO, jO), error = function(e) dominates(pr, i, j)),
             '</span><br><span>Is ', j, ' more desirable than ', i, '? ', tryCatch(dominates(pr, jO, iO), error = function(e) dominates(pr, j, i))
      )
    )
  ))
}

applyL1Axioms <- function(pr, i, j) {
  iO <- i |> as.numeric()
  jO <- j |> as.numeric()
  kDesTest <- function(pr, i, j) {
    if(length(pr$eqs) != 2) {
      return(NULL)
    }
    cpStrict <- cpMajorityComparison(pr, iO, jO, strictly = TRUE)

    iWin <- cpStrict$e1$winningCoalitions
    jWin <- cpStrict$e2$winningCoalitions
    KPij <- iWin |> sapply(length) |> unique() |> sort()
    KPji <- jWin |> sapply(length) |> unique() |> sort()
    if(length(intersect(KPij, KPji)) != 0) {
      return(NULL)
    }
    if(length(KPij) == 0 || length(KPji) == 0) {
      return(NULL)
    }
    return(list(
      KPij=KPij,
      KPji=KPji,
      iWin=iWin,
      jWin=jWin,
      IPij=setdiff(seq(length(pr$elements)-2), c(KPij, KPji))
    ))
  }

  steps <- list('<h3>Initial condition</h3>', pr)
  scores <- L1Scores(pr, c(i,j))
  i <- paste(i)
  j <- paste(j)
  if(scores[j] > scores[i]) {
    tmp <- i
    i <- j
    j <- tmp
    scores <- scores[c(i,j)]
  } else if(!(scores[i] > scores[j])) {
    return(append(steps, list(paste0('<h3>Nothing else to do</h3>', i, ' and ', j, ' are symmetric.'))))
  }
  if(dominates(pr, iO, jO)) {
    return(append(steps, list(paste0('<h3>Nothing else to do</h3>', i, ' is more desirable than ', j, '.'))))
  }
  if(length(pr$eqs) == 2) {
    test <- kDesTest(pr, i, j)
    if(!is.null(test)) {
      return(append(steps, list(paste0('<h3>Nothing else to do</h3>',
                                       i, ' is more <i>k</i>-desirable than ', j, ' for <i>k</i><span class="mathstuff"> &in; {', paste(test$KPij, collapse=', '),'}</span>.<br>',
                                       j, ' is more <i>k</i>-desirable than ', i, ' for <i>k</i><span class="mathstuff"> &in; {', paste(test$KPji, collapse=', '),'}</span>.<br>',
                                       i, ' is equally <i>k</i>-desirable as ', j, ' for <i>k</i><span class="mathstuff"> &in; {', paste(test$IPij, collapse=', '),'}</span>.<br>',
                                       'Because <span class="mathstuff">min{', paste(test$KPij, collapse=', '),'} < min{', paste(test$KPji, collapse=', '),'}</span>, <span class="mathstuff">', i, 'P', j, '</span>.'
      ))))
    }
  }
  ###########
  #   IWS   #
  ###########
  k <- (
    scores[[i]]
    |> ncol()
    |> seq()
    |> sapply(function(x) any(scores[[i]][,x] != scores[[j]][,x]))
    |> which()
  )[1]
  s <- which(scores[[i]][,k] != scores[[j]][,k])[1]
  if(k == ncol(scores[[i]]) - 1) {
    steps <- append(steps, list('<h3>Step 1 &mdash; Independence from the Worst Set</h3>Does not need to be applied.'))
  } else {
    eqs <- pr$eqs
    eqs[[k+1]] <- append(eqs[[k+1]], eqs[(k+2):length(eqs)] |> unlist(recursive = FALSE))
    pr <- PowerRelation(eqs[1:(k+1)])
    steps <- append(steps, list(
      paste0('<h3>Step 1 &mdash; Independence from the Worst Set</h3>Form a union over the equivalence classes from <span class="mathstuff">&Sigma;<sub>', k+1, '</sub></span> onwards.'),
      pr
    ))
  }
  eqs <- pr$eqs

  ###############
  # Per-Size CA #
  ###############
  htmlStr <- function(s) if(s == '{}') '&empty;' else stringr::str_replace_all(s, '[,{}]','')
  Bij <- (lapply(s:length(pr$elements), function(x) if(scores[[i]][x,k] <= scores[[j]][x,k]) NULL else (eqs[[k]][which(sapply(eqs[[k]], length) == x)] |> Filter(f = function(S) !(j %in% S)))[1:(scores[[i]][x,k] - scores[[j]][x,k])]) |> unlist(recursive = FALSE))
  Bji <- (lapply(s:length(pr$elements), function(x) if(scores[[j]][x,k] <= scores[[i]][x,k]) NULL else (eqs[[k]][which(sapply(eqs[[k]], length) == x)] |> Filter(f = function(S) !(i %in% S)))[1:(scores[[j]][x,k] - scores[[i]][x,k])]) |> unlist(recursive = FALSE))

  iIndexes <- pr$elementLookup(i) |> Filter(f = function(x) (
    x[1] < k
    || (x[1] == k && length(eqs[[x[1]]][[x[2]]]) < s)
    || (x[1] == k && length(eqs[[x[1]]][[x[2]]]) >= s && any(sapply(Bij, identical, y=eqs[[x[1]]][[x[2]]])) == FALSE)
  ))
  jIndexes <- pr$elementLookup(j) |> Filter(f = function(x) (
    x[1] < k
    || (x[1] == k && length(eqs[[x[1]]][[x[2]]]) <= s)
    || (x[1] == k && length(eqs[[x[1]]][[x[2]]]) > s && any(sapply(Bji, identical, y=eqs[[x[1]]][[x[2]]])) == FALSE)
  ))
  both <- intersect(iIndexes, jIndexes)
  iIndexes <- setdiff(iIndexes, both)
  jIndexes <- setdiff(jIndexes, both)
  if(length(iIndexes) != length(jIndexes)) {
    print('pr:'); print(pr); print('iIndexes:'); print(iIndexes); print('jIndexes'); print(jIndexes)
    stop('Did not find the same number of coalitions for i and j')
  }
  iIndexes <- iIndexes[iIndexes |> sapply(function(x) paste0(strrep('b', x[1]), 'a', strrep('b', length(eqs[[x[1]]][[x[2]]])))) |> order()]
  jIndexes <- jIndexes[jIndexes |> sapply(function(x) paste0(strrep('b', x[1]), 'a', strrep('b', length(eqs[[x[1]]][[x[2]]])))) |> order()]
  if(seq_along(iIndexes)
     |> sapply(function(x) iIndexes[[x]][1] != jIndexes[[x]][1])
     |> any()
  ) {
    print('pr:'); print(pr); print('iIndexes:'); print(iIndexes); print('jIndexes'); print(jIndexes)
    stop('Not all coalitions appear to be in the same equivalence class')
  }
  if(seq_along(iIndexes)
     |> sapply(function(x) length(eqs[[iIndexes[[x]][1]]][[iIndexes[[x]][2]]]) != length(eqs[[jIndexes[[x]][1]]][[jIndexes[[x]][2]]]))
     |> any()
  ) {
    print('pr:'); print(pr); print('iIndexes:'); print(iIndexes); print('jIndexes'); print(jIndexes)
    stop('Not all coalitions appear to be of the same size')
  }
  froms <- lapply(iIndexes, function(x) setdiff(eqs[[x[1]]][[x[2]]], i))
  tos <- lapply(jIndexes, function(x) setdiff(eqs[[x[1]]][[x[2]]], j))
  allCoals <- createPowerset(setdiff(pr$elements, c(i,j)))
  missingFroms <- setdiff(allCoals, froms)
  missingTos <- setdiff(allCoals, tos)
  π <- structure(
    append(tos, missingTos),
    names=c(sapply(froms, coalToKey), sapply(missingFroms, coalToKey))
  )

  for(iIndex in pr$elementLookup(i)) {
    S <- eqs[[iIndex[1]]][[iIndex[2]]]
    if(j %in% S) next
    S <- setdiff(S, i)
    eqs[[iIndex[1]]][[iIndex[2]]] <- c(i, π[[coalToKey(S)]]) |> as.numeric() |> sort()
  }
  pr <- PowerRelation(eqs)
  if(all(names(π) == sapply(π, coalToKey))) {
    steps <- append(steps, '<h3>Step 2 &mdash; Per-Size Coalitional Anonymity</h3>No permutation needs to be applied.')
  } else {
    steps <- append(steps, list(
      paste0('<h3>Step 2 &mdash; Per-Size Coalitional Anonymity</h3>Apply the following permutation <span class="mathstuff">&pi;: 2<sup>N\\{', i, ',', j, '}</sup></span><br><table class="mathstuff tablestuff"><tr><td>S</td><td>',
             paste(sapply(names(π), htmlStr), collapse = '</td><td>'), '</td></tr>',
             '<tr><td>&pi;(S)</td><td>', paste(sapply(π, function(x) htmlStr(coalToKey(x))), collapse = '</td><td>')
             , '</td></tr></table>'
      )
    ))
  }
  steps <- append(steps, list(structure(pr, meta="(a)")))

  #############
  #    CaI    #
  #############
  prOld <- pr
  eqs <- pr$eqs
  Bij <- lapply(Bij, function(S) c(π[[coalToKey(setdiff(S,i))]], i) |> sort())
  E <- append(Bij, Bji)
  steps <- append(steps, list(paste0('<h3>Step 3 &mdash; Consistency after Indifference</h3>To apply Consistency after Indifference, we first move the coalitions <span class="mathstuff">&Sigma; = {', paste(sapply(E, paste, collapse=''), collapse=', '), '}</span> from <span class="mathstuff">&Sigma;<sub>', length(eqs)-1, '</sub></span> to <span class="mathstuff">&Sigma;<sub>', length(eqs), '</sub></span><br>')))

  castTo <- paste0('as.', class(unlist(eqs[[length(eqs)-1]]))[1])
  E <- lapply(E, function(v) do.call(castTo, list(v)))
  eqs[[length(eqs)-1]] <- setdiff(eqs[[length(eqs)-1]], E)
  eqs[[length(eqs)]] <- append(E, eqs[[length(eqs)]])
  pr <- PowerRelation(Filter(function(eq) length(eq) > 0, eqs))

  steps <- append(steps, list(structure(pr, meta="(b)"), paste0('Notice that ', i, ' and ', j, ' are now symmetric, since <span class="mathstuff">S &cup; {', i, '} ~<sup>(b)</sup> S &cup; {', j, '}</span> for all <span class="mathstuff">S &in; 2<sup>N \\ {', i, ',', j, '}</sup>, ', i, 'I<sup>&scsim;<sup>(b)</sup></sup>', j, '</span>.<br>Consider now the ranking')))
  eqs <- prOld$eqs
  pr2 <- PowerRelation(list(
    unlist(eqs[1:(length(eqs)-1)], recursive = FALSE),
    eqs[[length(eqs)]]
  ))
  steps <- append(steps, list(structure(pr2, meta="(c)")))
  steps <- append(steps, list(
    paste0('A solution satisfying Consistency after Indifference (starting with indifference from <span class="mathstuff">&scsim;<sup>(b)</sup></span>) should produce the same ranking for <span class="mathstuff">&scsim;<sup>(a)</sup></span> and <span class="mathstuff">&scsim;<sup>(c)</sup>, ', i, 'R<sup>&scsim;<sup>(a)</sup></sup>', j, ' &hArr; ', i, 'R<sup>&scsim;<sup>(c)</sup></sup>', j, '</span>.')
  ))

  if(dominates(pr2, iO, jO)) {
    steps <- append(steps, list(
      paste0('<h3>Step 4 &mdash; Desirability or <i>k</i>-DD</h3>', i, ' is strictly more desirable than ', j, ', therefore <span class="mathstuff">', i, 'P<sup>&scsim;</sup>', j, '</span>.<br><i>k</i>-DD does not hold, because there is no size <i>k</i> in <span class="mathstuff">&scsim;<sup>(c)</sup></span> for which ', j, ' is more <i>k</i>-Desirable than ', i, '.')
    ))
  } else {
    test <- kDesTest(pr2, i, j)
    stopifnot(!is.null(test))
    steps <- append(steps, list(
      paste0('<h3>Step 4 &mdash; Desirability or <i>k</i>-DD</h3>',
             'Desirability does not hold, for example, as <span class="mathstuff">', paste(sort(c(i, test$iWin[[1]])), collapse=''), ' &sc; ', paste(sort(c(j, test$iWin[[1]])), collapse=''), '</span> while <span class="mathstuff">', paste(sort(c(j, test$jWin[[1]])), collapse=''), ' &sc; ', paste(sort(c(i, test$jWin[[1]])), collapse=''), '</span>.<br>',
             i, ' is more <i>k</i>-desirable than ', j, ' for <i>k</i><span class="mathstuff"> &in; {', paste(test$KPij, collapse=', '),'}</span>.<br>',
             j, ' is more <i>k</i>-desirable than ', i, ' for <i>k</i><span class="mathstuff"> &in; {', paste(test$KPji, collapse=', '),'}</span>.<br>',
             i, ' is equally <i>k</i>-desirable as ', j, ' for <i>k</i><span class="mathstuff"> &in; {', paste(test$IPij, collapse=', '),'}</span>.<br>',
             '<h3>Because <span class="mathstuff">min{', paste(test$KPij, collapse=', '),'} < min{', paste(test$KPji, collapse=', '),'}</span>, <span class="mathstuff">', i, 'P', j, '</span></h3>'
    )))
  }

  steps
}

# applyLexAxioms(as.PowerRelation('(3 ~ 4 ~ 23 ~ 14 ~ 24 ~ 134) ≻ (∅ ~ 2 ~ 12 ~ 13 ~ 234 ~ 1234) ≻ 1 ≻ 34 ≻ 123 ≻ 124'), 1, 2)
# applyL1Axioms(
#   PowerRelation(list(list(c('1','4','6'), c('2','5','6','7','8'), c('2','3','4','5','6','7','8','9')))) |> appendMissingCoalitions(),
#   # as.PowerRelation('146 ~ 25678 ~ 23456789') |> appendMissingCoalitions(),
#   1, 2
# )

