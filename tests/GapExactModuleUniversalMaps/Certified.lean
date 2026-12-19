import GapExactModuleUniversalMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapExactModuleUniversalMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapExactModuleUniversalMaps "article.tex" using GapExactModuleUniversalMaps.Proofs
