import GapTopology3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTopology3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTopology3 "article.tex" using GapTopology3.Proofs
