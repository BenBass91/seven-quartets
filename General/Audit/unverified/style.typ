#let dark=rgb("#152e42")
#let blue=rgb("#16547b")
#let green=rgb("#006860")
#let pale=rgb("#e9f4f1")
#let gray=rgb("#506679")
#let divider=rgb("#cbd8df")
#let sans="IBM Plex Sans"
#let repo="https://github.com/BenBass91/seven-quartets"
#let tag=repo+"/blob/94a0cdf5e35540c0782745e3646acb527342f244/"
#let full=tag+"General/Theorem.pdf"
#let journal(body, title:"Verification record",short:"VERIFICATION",foot:"For project review")={
  set document(title:title, author:"OpenAI ChatGPT and Codex · research directed by Benjamin A. Soldate")
  set page(paper:"us-letter",margin:(left:0.82in,right:0.82in,top:0.92in,bottom:0.86in),
    header:context [
     #set text(font:sans,size:9pt,weight:"bold",fill:green)
     UNITARY ZERO PATTERNS #h(9pt) / #h(9pt) #short #h(1fr) #text(fill:gray)[16 DEC 2026]
     #v(-3pt)#line(length:100%,stroke:0.8pt+divider)
    ],footer:context [
      #line(length:100%,stroke:0.65pt+divider)
      #v(-3pt)
      #set text(font:sans,size:8.6pt,fill:gray)
      #foot #h(1fr) #counter(page).display() / #counter(page).final().first()
    ])
  set text(font:"Libertinus Serif",size:11.5pt, fill:dark,lang:"en")
  set par(leading:0.55em,justify:false,spacing:0.85em)
  show link: it=>text(fill:blue,weight:"bold",it)
  show heading.where(level:1): it=>block(above:0pt,below:10pt)[#text(font:sans,size:22pt,weight:"bold",fill:dark,it.body)]
  show heading.where(level:2): it=>block(above:14pt,below:6.5pt)[#text(font:sans,size:13.0pt,weight:"bold",fill:green,it.body)]
  show raw: it=>text(size:9.2pt,font:"DejaVu Sans Mono",it)
  show math.equation.where(block:true):set block(above:7pt,below:7pt)
  set list(indent:0pt,body-indent:12pt,spacing:6pt)
  body
}
#let call(x)=block(fill:pale,inset:(x:12pt,y:10pt),width:100%,above:10pt,below:10pt,stroke:(left:2pt+green),x)
#let note(x)=block(above:8pt,below:8pt)[#set text(font:sans,size:9.4pt,fill:gray);#set par(leading:0.5em);#x]
