library(shiny)
library(shinyjs)
library(sortable)
library(socialranking)

source('axioms.R', local = TRUE)
source('lexsolutions.R', local = FALSE)

options(shiny.mathjax = NULL)

# &scsim; ≥
# &sc; >
# &sim; ~
# &pi; pi
# &Sigma; E
formatPrToHtml <- function(pr, replaceLastEq = FALSE, underbrace = FALSE, format=c('mathjax','html')) {
  format <- format[1]
  symbols <- if(format == 'html') {
    c('E'='&Sigma;', '>='='&scsim;', '>'='&sc;', '~'='~', '{}'='&empty;') #'&sim;'
  } else {
    c('E'='\\Sigma', '>='='\\succsim', '>'='\\succ', '~'='\\sim', '{}'='\\emptyset')
  }
  res <- if(replaceLastEq) {
    paste0(PowerRelation(pr$eqs[1:(length(pr$eqs)-1)]) |> capture.output())
  } else {
    capture.output(pr)
  }

  res <- strsplit(res, '>')[[1]]
  if(underbrace) {
    if(format == 'html') {
      res <- sapply(seq_along(res), function(i) paste0(
        '<span class="underbrace-container"><span class="underbrace-text">', res[i],
        '</span><span class="underbrace-label">', symbols['E'], '<sub>', i, '</sub></span></span>'
      ))
    } else {
      res <- sapply(seq_along(res), function(i) paste0(
        '\\underbrace{', res[i], '}_{', symbols['E'], '_{', i, '}}'
      ))
    }
  }

  res <- gsub('~', symbols['~'], res, fixed = TRUE) |> paste(collapse = symbols['>'])
  if(replaceLastEq) {
    if(format == 'html') {
      res <- paste0(res, ' ', symbols['>'], ' ', symbols['E'], '<sub>', length(pr$eqs), '</sub>')
    } else {
      res <- paste0(res, ' ', symbols['>'], ' ', symbols['E'], '_{', length(pr$eqs), '}')
    }
  }
  res <- gsub('{}', symbols['{}'], res, fixed = TRUE)
  if(!is.null(attr(pr, 'meta'))) {
    if(format == 'html') {
      res <- paste0(symbols['>='], '<sup>', attr(pr, 'meta'), '</sup>: ', res)
    } else {
      res <- paste0(symbols['>='], '^{', attr(pr, 'meta'), '}: ', res)
    }
  }
  res
}

formatRankingToHtml <- function(ranking, name, format = c('mathjax', 'html')) {
  if(format[1] == 'html') {
    (
      ranking
      |> gsub(pattern='>', replacement = paste0(' P<sub>', name, '</sub> '), fixed = TRUE)
      |> gsub(pattern='~', replacement = paste0(' I<sub>', name, '</sub> '), fixed = TRUE)
    )
  } else {
    (
      ranking
      |> gsub(pattern='>', replacement = paste0('\\ P^{\\succsim}_{', name, '}\\ '), fixed = TRUE)
      |> gsub(pattern='~', replacement = paste0('\\ I^{\\succsim}_{', name, '}\\ '), fixed = TRUE)
    )
  }
}

ui <- fluidPage(
  shinyjs::useShinyjs(),
  titlePanel('The Application of Axioms'),
  tags$style('.tab-pane {
  padding: 0 1em;
  max-width: 1600px;
  margin: auto;
}
.MathJax_Display {
  text-align: left !important;
}
.tab-content {
  border-left: 1px solid #ddd;
  border-bottom: 1px solid #ddd;
  border-right: 1px solid #ddd;
  border-radius: 0 0 10px 10px;
  padding-bottom: 20px;
  margin-bottom: 100px;
}
#axioms {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-evenly;
}
.oneAxiom {
  flex: 1;
  cursor: pointer;
  user-select: none;
  min-width: 450px;
  max-width: 600px;
  border: 1px solid #ccc;
  padding: 20px;
  margin: 15px;
  border-radius: 8px;
  transition: all 0.3s ease;
  overflow-x: hidden;
}
.oneAxiom:hover {
  box-shadow: 0px 3px 15px rgba(0,0,0,0.2);
  transform: scale(1.05);
}
.implyRelation {
  background-color: #DAF7A6;
}
[for="prInput"] {
  display: none;
}
#prInputContainer {
  padding: 3em 1em 1em 1em;
  background: rgb(192,192,192);
  background: linear-gradient(193deg, rgba(221,229,236,1) 0%, rgba(238,248,255,1) 100%);
  border: 2px solid rgba(190, 192, 200);
  border-radius: 4px 4px 4px 0;
  margin-bottom: 0;
  text-align: center;
}
#prInputContainer .form-group, #selectedAxContainer .form-group, #selectedAxContainer .selectize-control {
  margin-bottom: 0;
}
#prInput {
  padding: 24px 12px;
}
#prInputApply {
  padding: 14px;
}
.mathstuff {
  font-family: "NotoSansMath.ttf";
  text-wrap: nowrap;
  font-size: 1.2em;
  overflow-x: auto;
  scrollbar-base-color:#ffeaff;
}
.tablestuff, .tablestuff tr, .tablestuff td {
  border-bottom: 1px solid black;
  border-top: 1px solid black;
  padding: .2em .5em .2em .5em;
  text-align: center;
}

.tablestuff td:first-child {
  text-align: right;
}

.underbrace-container {
  display: inline-block;
  text-align: center;
  position: relative;
  margin: 0px 10px 20px 10px;
}

.underbrace-text {
  display: inline-block;
}

.underbrace-label {
  position: absolute;
  top: 100%;
  left: 50%;
  transform: translateX(-50%);
  font-size: 1.1em;
  white-space: nowrap;
}

.underbrace-text::after {
  content: "";
  display: block;
  width: 100%;
  height: 0;
  border-bottom: 1px solid black;
  margin-top: 2px;
  position: relative;
}
'),
  withMathJax(),
  tabsetPanel(
    tabPanel(
      'Application',
      br(),
      h2('Applying the Axioms', style='margin-top: 0;'),
      div(
        id = 'prInputContainer',
        actionButton('gen3', 'n=3', width='10%'),
        actionButton('gen4', 'n=4', width='10%'),
        actionButton('gen5', 'n=5', width='10%'),
        fluidRow(
          column(10, textInput('prInput', 'Power Relation', value = '(15 ~ 23) > (14 ~ 145 ~ 234 ~ 235 ~ 13 ~ 25) > ...', placeholder = '123 > (12 ~ 2) > 1 > S', width = '100%')),
          column(2, actionButton('prInputApply', label = 'Enter', icon = icon('right-to-bracket'), width = '100%', class='btn-primary')),
          style = 'max-width: 1024px; margin: auto'
        ),
        helpText(HTML('Add "> S" at the end to put all remaining coalitions in that equivalence class.<br>Add "> ..." at the end to generate a random sequence of equivalence classes.<br>The random seed is determined by the input length.'))
      ),
      br(),
      uiOutput('pr', class = 'mathstuff', style = 'line-height: 1.8em; margin-bottom:1em; font-size:1.5em; padding-left:.5em; padding-right:.5em; text-align:center'),
      div(style = 'display: inline-block', selectInput('p1', 'Compare', '', width = '72px')),
      div(style = 'display: inline-block', selectInput('p2', 'to', '', width = '72px')),
      hr(),
      tabsetPanel(
        tabPanel('Lexcel', uiOutput('appliedLexAx')),
        tabPanel('L1', uiOutput('appliedL1Ax')),

      )
    ),
    tabPanel(
      'Axioms',
      br(),
      h2('List of axioms', style='margin-top: 0;'),
      p(HTML('Axioms with a<span class="implyRelation" style="display: inline-block;padding: 0.5em;transform: rotate(-2deg)"> colored background </span>directly impose a relation over a subset of elements if the given condition in a power relation is met.')),
      p('The other axioms describe a sort-of conditional rule. For a given power relation, if a ranking solution produced a specific order over a subset of elements, transforming the power relation must alter (or must not alter) the ranking over the subset of elements as well.'),
      uiOutput('axioms')
    )
  ),
  tags$script("$('#axioms').on('click', '.oneAxiom', function(evt) { Shiny.setInputValue('clicked_axiom', evt.currentTarget.id, {priority: 'event'}); });")
)

server <- function(input, output, session) {
  descrs <- reactiveValues(
    '\\$VALS' = 'N',
    '\\$UIJ' = r'{\\mathcal{P}(N \\setminus \\{i,j\\})}',
    '\\$PR' = r'{\\succsim}',
    '\\$PS' = r'{\\mathcal{P}(N)}',
    '\\$A' = r'{\\mathcal{R}(\\mathcal{P}(N))}',
  )

  pr <- reactiveVal(as.PowerRelation('(15 ~ 23) > (14 ~ 145 ~ 234 ~ 235 ~ 13 ~ 25) > (34 ~ 135 ~ 2345) > ({} ~ 2 ~ 125 ~ 134 ~ 1345) > (1 ~ 45 ~ 345 ~ 1234) > 245 > (35 ~ 123 ~ 1235 ~ 12345) > (3 ~ 1245) > (4 ~ 12) > 24 > (5 ~ 124)'))

  axioms <- reactiveVal()

  observe({
    axioms(lapply(list(axDesirability, axCoalitionAnonymity, axIWS, axSDD, axSCA, axCI), function(x) {
      d <- x$description
      s <- x$shortDesc
      for(name in names(descrs)) {
        d <- gsub(name, descrs[[name]], d)
        s <- gsub(name, descrs[[name]], s)
      }
      x$description <- d
      x$shortDesc <- s
      x
    }))
  })

  observeEvent(input$gen3, {
    pr(c('1','2','3') |> createPowerset() |> generateRandomPowerRelation())
    updateTextInput(inputId = 'prInput', value = capture.output(pr()))
  })
  observeEvent(input$gen4, {
    pr(c('1','2','3','4') |> createPowerset() |> generateRandomPowerRelation())
  })
  observeEvent(input$gen5, {
    pr(c('1','2','3','4','5') |> createPowerset() |> generateRandomPowerRelation())
  })

  output$axioms <- renderUI({
    withMathJax(
      lapply(seq_along(axioms()), function(i) {
        ax <- axioms()[[i]]
        tags$div(
          id = paste0('axiom_', i),
          class = c('oneAxiom', if(ax$imposesR) 'implyRelation'),
          tags$h4(ax$name),
          tags$div(shiny::HTML(ax$shortDesc)),
        )
      })
    )
  })

  observeEvent(input$clicked_axiom, {
    axiom_index <- as.numeric(strsplit(input$clicked_axiom, "_")[[1]][2])
    ax <- axioms()[[axiom_index]]

    # Content for the modal
    modal_content <- tagList(
      tags$h4('Definition'),
      tags$div(withMathJax(shiny::HTML(ax$description)))
    )

    showModal(modalDialog(
      title = ax$name,
      modal_content
    ))
  })

  observeEvent(input$prInputApply, {
    l <- nchar(input$prInput)

    prIn <- gsub('\\s+','',input$prInput)
    if(endsWith(prIn, '>S')) {
      pr(
        gsub('>S', '', prIn) |> as.PowerRelation() |> appendMissingCoalitions()
      )
    } else if(endsWith(prIn, '>...')) {
      set.seed(l)
      prIn <- gsub(r'{>\.\.\.$}', '', prIn)
      prPr <- as.PowerRelation(prIn)

      els <- prPr$elements
      allCoals <- createPowerset(els)
      missing <- setdiff(allCoals, unlist(prPr$eqs, recursive = FALSE))
      missing <- sample(missing, length(missing))
      prIn <- paste0(
        prIn, '>', paste(missing[[1]], collapse=''),
        missing[-1] |> sapply(function(m) paste(m, collapse='')) |> sapply(function(m) paste0(sample(c('>','~'),1), m)) |> paste(collapse = '')
      )
      pr(as.PowerRelation(prIn))
    } else if(grepl("^\\.+$", prIn)) {
      pr(1:nchar(prIn) |> createPowerset() |> generateRandomPowerRelation())
    } else {
      pr(as.PowerRelation(prIn))
    }
  })

  output$pr <- renderUI({
    res <- formatPrToHtml(pr(), format = 'html')
    sol1 <- capture.output(lexcelRanking(pr())) |> formatRankingToHtml('lex', format = 'html')
    sol2 <- capture.output(L1Ranking(pr())) |> formatRankingToHtml('L<sup>(1)</sup>', format = 'html')
    HTML(paste0(res, '<br>', sol1, '<br>', sol2))
  })

  observe({
    newChoices <- pr()$elements
    updateSelectInput(session, 'p1', choices = newChoices)
    updateSelectInput(session, 'p2', choices = newChoices, selected = newChoices[2])
  })

  output$appliedLexAx <- renderUI({
    appliedAxioms <- applyLexAxioms(pr(), input$p1, input$p2)
    for(i in seq_along(appliedAxioms)) {
      if(is.PowerRelation(appliedAxioms[[i]])) {
        appliedAxioms[[i]] <- paste0('<span class="mathstuff">', formatPrToHtml(appliedAxioms[[i]], i != 2, i == 2, format = 'html'), '</span>')
      }
    }
    HTML(paste(appliedAxioms, collapse='<br>'))
  })

  output$appliedL1Ax <- renderUI({
    appliedAxioms <- applyL1Axioms(pr(), input$p1, input$p2)
    for(i in seq_along(appliedAxioms)) {
      if(is.PowerRelation(appliedAxioms[[i]])) {
        appliedAxioms[[i]] <- paste0('<span class="mathstuff">', formatPrToHtml(appliedAxioms[[i]], i != 2, i == 2, format = 'html'), '</span>')
      }
    }
    HTML(paste(appliedAxioms, collapse='<br>'))
  })
}

shinyApp(ui, server)
