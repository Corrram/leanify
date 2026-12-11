import GapFinsuppMN1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFinsuppMN1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFinsuppMN1 "article.tex" using GapFinsuppMN1.Proofs
