import GapModuleTransposition.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapModuleTransposition.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapModuleTransposition "article.tex" using GapModuleTransposition.Proofs
