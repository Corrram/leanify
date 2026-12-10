import GapFinsuppMN2.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFinsuppMN2.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFinsuppMN2 "article.tex" using GapFinsuppMN2.Proofs
