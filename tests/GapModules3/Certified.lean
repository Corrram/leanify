import GapModules3.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapModules3.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapModules3 "article.tex" using GapModules3.Proofs
