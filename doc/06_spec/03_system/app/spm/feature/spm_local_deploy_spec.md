# SPM local deployment server

REQ-SPM-DEPLOY-001 is exercised by `test/03_system/app/spm/feature/spm_local_deploy_spec.spl`.

Run local deployment tools in an isolated home with `sh test/03_system/app/spm/fixtures/deploy.shs`. Expect exit zero, private server protocol success, route and permission enforcement, and six fixture submissions. The test uses no developer accounts or external endpoints.
