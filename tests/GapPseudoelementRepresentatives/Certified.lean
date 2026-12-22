import GapPseudoelementRepresentatives.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPseudoelementRepresentatives.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPseudoelementRepresentatives "article.tex" using GapPseudoelementRepresentatives.Proofs
