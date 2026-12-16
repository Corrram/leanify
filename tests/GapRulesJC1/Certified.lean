import GapRulesJC1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRulesJC1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRulesJC1 "article.tex" using GapRulesJC1.Proofs
